#!/usr/bin/env python3
"""Compare a candidate store with a replica of the live store on captured
traffic, window after window, a little behind the live traffic.

usage: nearline.py --state DIR --baseline URL --candidate URL [--from TIMESTAMP]
                   [--until TIMESTAMP] [--window SECONDS] [--lag SECONDS]
                   [--follow] [--max-windows N] [--reads-only]
                   [--es URL] [--index NAME] [--service NAME]
                   [--baseline-options "OPTIONS"] [--candidate-options "OPTIONS"]
                   [--state-check-every N] [--max-differences N] [--keep-files]
                   [--stop-on-divergence] [--accept-unfinished]
       nearline.py --state DIR --report

Both stores start from the same copy of the data. Per window of captured
requests (see replay_sparql.py for where they come from) this script

  1. freezes the requests that started in the window, without the updates the
     live store refused;
  2. replays that list on the baseline, a replica of the live store that no
     user depends on, and then on the candidate;
  3. compares the answers with compare_results.py and appends one line with
     the outcome to DIR/windows.jsonl;
  4. removes the list and the answers, and moves on to the next window.

Nothing is sent to the live store and nothing sits between it and its users.
The baseline is a replica because both stores must be asked at the same place
in the stream of updates: the live store has moved on by the time a window is
replayed.

DIR/windows.jsonl holds counts, durations, and per differing request its id
in the capture, a hash of its text and the size of both answers. It holds no
query text, no answer and no error message of a store. DIR/state.json says
where the next window starts; run the script again with the same DIR to go on.

A window that was not finished leaves the two stores in an unknown state: one
may have received updates the other has not. The script then stops and says
so. What it repairs itself: when a store could not be reached, the next run
sends the window to the stores that have not had it, and when both replays
were done and only the comparison was missing, the next run makes it. With
--reads-only no store changes, and an unfinished window is taken again.

With --state-check-every N the triples per graph are counted on both stores
after every N windows (see compare_stores.py), which shows in how many graphs
the two have grown apart.

Options of replay_sparql.py that only one side needs go in --baseline-options
and --candidate-options, for example
    --candidate-options "--union-default-graph --label 'oxigraph 0.5.13'"
"""

import argparse
import collections
import hashlib
import json
import os
import shlex
import shutil
import signal
import subprocess
import sys
import threading
import time
from datetime import datetime, timedelta, timezone

import answers
import compare_results
import compare_stores
import replay_sparql

HERE = os.path.dirname(os.path.abspath(__file__))
REPLAY = os.path.join(HERE, "replay_sparql.py")
# what the driver decides itself: not for --baseline-options or --candidate-options
OWN_OPTIONS = ("--queries-file", "--target", "--results-file", "--export-queries", "--from", "--until",
               "--before", "--es", "--index", "--service", "--limit", "--reads-only", "--skip-refused-updates")
SAME_SETTINGS = ("baseline", "candidate", "es", "index", "service", "reads_only")


def now():
    return datetime.now(timezone.utc)


def some(count, word):
    return f"{count} {word}{'' if count == 1 else 's'}"


def parse_args(argv=None):
    # argparse takes a value that starts with -- for an option of its own
    joined, words = [], iter(sys.argv[1:] if argv is None else argv)
    for word in words:
        if word in ("--baseline-options", "--candidate-options"):
            word += "=" + next(words, "")
        joined.append(word)
    argv = joined
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--state", required=True, metavar="DIR",
                        help="folder for state.json, windows.jsonl and the files of the window at work")
    parser.add_argument("--report", action="store_true", help="print the totals of DIR/windows.jsonl and stop")
    parser.add_argument("--baseline", metavar="URL", help="SPARQL endpoint of the replica of the live store")
    parser.add_argument("--candidate", metavar="URL", help="SPARQL endpoint of the store to compare with it")
    parser.add_argument("--from", dest="from_timestamp", metavar="TIMESTAMP",
                        help="start of the first window, for a new DIR: the moment the copy of the data that both "
                             "stores were seeded from was taken (ISO 8601, read as UTC without an offset)")
    parser.add_argument("--until", metavar="TIMESTAMP", help="stop at this moment (default: go on to the present)")
    parser.add_argument("--window", type=int, default=300, metavar="SECONDS",
                        help="length of a window (default: 300)")
    parser.add_argument("--lag", type=int, default=600, metavar="SECONDS",
                        help="only take a window that ended at least this long ago: a request is in the capture "
                             "once it has been answered and indexed, so give more than the longest request takes "
                             "(default: 600)")
    parser.add_argument("--follow", action="store_true",
                        help="wait for the next window to be old enough instead of stopping")
    parser.add_argument("--max-windows", type=int, default=None, metavar="N", help="stop after N windows")
    parser.add_argument("--reads-only", action="store_true",
                        help="replay the reads only, so that neither store changes")
    parser.add_argument("--es", default="http://elasticsearch:9200", help="Elasticsearch base URL")
    parser.add_argument("--index", default=None, help="Elasticsearch index (default: every http-log-* index)")
    parser.add_argument("--service", default="virtuoso", help="fields.compose_service of the live store")
    parser.add_argument("--baseline-options", default="", metavar="OPTIONS",
                        help="more options of replay_sparql.py for the replay on the baseline")
    parser.add_argument("--candidate-options", default="", metavar="OPTIONS",
                        help="more options of replay_sparql.py for the replay on the candidate")
    parser.add_argument("--state-check-every", type=int, default=0, metavar="N",
                        help="count the triples per graph on both stores after every N windows with requests "
                             "(default: never); one heavy query per store")
    parser.add_argument("--max-differences", type=int, default=50, metavar="N",
                        help="differing requests to list per window (default: 50)")
    parser.add_argument("--keep-files", action="store_true",
                        help="keep the request list, the answers and the replay output of every window under "
                             "DIR/kept. They hold query text")
    parser.add_argument("--stop-on-divergence", action="store_true",
                        help="stop after the window in which an update took effect on one store only")
    parser.add_argument("--accept-unfinished", action="store_true",
                        help="go on after a window that was not finished, although the two stores may no longer "
                             "hold the same data")
    return parser.parse_args(argv)


def read_json(path):
    with open(path, encoding="utf-8") as handle:
        return json.load(handle)


def write_json(path, value):
    """Replace the file in one step, so that a stop in between leaves the old one."""
    with open(path + ".tmp", "w", encoding="utf-8") as handle:
        json.dump(value, handle, indent=1)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(path + ".tmp", path)


def append_line(path, value):
    with open(path, "a", encoding="utf-8") as handle:
        handle.write(json.dumps(value) + "\n")
        handle.flush()
        os.fsync(handle.fileno())


def last_window(path):
    """Where the window of the last line of windows.jsonl starts; None without one."""
    try:
        with open(path, "rb") as handle:
            end = position = handle.seek(0, os.SEEK_END)
            tail = b""
            while position > 0 and b"\n" not in tail.rstrip(b"\n"):
                position = max(0, position - 65536)
                handle.seek(position)
                tail = handle.read(end - position)
        return json.loads(tail.rstrip(b"\n").split(b"\n")[-1])["window"]["from"]
    except (OSError, ValueError, KeyError, TypeError):
        return None


def side_options(text, option):
    try:
        words = shlex.split(text)
    except ValueError as exc:
        sys.exit(f"{option}: {exc}")
    for word in words:
        if word.split("=", 1)[0] in OWN_OPTIONS:
            sys.exit(f"{option}: {word.split('=', 1)[0]} is set by nearline.py itself")
    return words


def run_replay(arguments, log):
    """Run replay_sparql.py and return its exit status; its output, which can
    hold query text, goes to the file. When this script is stopped, the replay
    is asked to stop as well, and it keeps the answers it has."""
    with open(log, "w", encoding="utf-8") as handle:
        replay = subprocess.Popen([sys.executable, "-B", REPLAY, *arguments], stdout=handle,
                                  stderr=subprocess.STDOUT)
        try:
            return replay.wait()
        finally:
            if replay.poll() is None:
                replay.terminate()
                replay.wait()


def brief(record):
    """What an answer looked like, without anything of its content."""
    answered = record.get("kind") != "update" and not compare_results.failed(record)
    shown = {"status": record.get("status"), "error": record.get("error_class"), "rows": record.get("rows"),
             "distinct_rows": record.get("distinct_rows"),
             "row_limit": answers.at_row_limit(record) if answered else None}
    return {key: value for key, value in shown.items() if value is not None}


def summarize(result, baseline, list_meta, limit):
    """The outcome of one window: counts, and the differing requests by id and hash."""
    summary = {
        "requests": result["matched"],
        "reads": dict(result["reads"]),
        "updates": dict(result["updates"]),
        "refused_updates_left_out": list_meta.get("refused_updates_left_out"),
        "updates_without_captured_status": list_meta.get("updates_without_captured_status"),
        "baseline_failures": dict(result["baseline_errors"]),
        "candidate_failures": dict(result["candidate_errors"]),
        "baseline_row_limits": {str(key): count for key, count in result["baseline_row_limits"].items()},
        "candidate_row_limits": {str(key): count for key, count in result["candidate_row_limits"].items()},
        "timing": result["timing"],
        "state_divergence": result["state_divergence"],
        "state_doubt": result["state_doubt"],
    }
    # Does the replica do with a request what the live store did? An update
    # that the live store accepted and the replica refuses says that the
    # capture is not complete (a text that was cut, for one) or that the
    # replica no longer holds the same data.
    other_outcome = collections.Counter()
    for record in baseline.values():
        status = record.get("captured_status")
        if status is not None and (200 <= status < 300) == compare_results.failed(record):
            kind = "update" if compare_results.is_update(record) else "read"
            other_outcome[f"{kind} that the live store accepted failed on the baseline" if 200 <= status < 300
                          else f"{kind} that the live store refused was accepted on the baseline"] += 1
    summary["baseline_unlike_live_store"] = dict(other_outcome)
    differing = [(verdict, base, cand) for verdict, pairs in result["examples"].items() for base, cand in pairs]
    differing.sort(key=lambda item: item[1].get("seq") or 0)
    summary["differences"] = [
        {"seq": base.get("seq"), "_id": base.get("_id"), "kind": base.get("kind"), "verdict": verdict,
         "query": hashlib.sha256(str(base.get("sparql")).encode("utf-8", "backslashreplace")).hexdigest()[:16],
         "baseline": brief(base), "candidate": brief(cand)}
        for verdict, base, cand in differing[:limit]]
    summary["differences_not_listed"] = max(0, len(differing) - limit)
    return summary


def window_line(summary):
    window = summary["window"]
    text = f"{window['from']} to {window['before']}: "
    if summary.get("unfinished"):
        return text + "not finished, left as it is"
    text += some(summary["requests"], "request")
    if not summary["requests"]:
        return text
    reads, updates = summary["reads"], summary["updates"]
    same = sum(reads.get(name, 0) for name in compare_results.COMPARABLE)
    text += (f", {some(sum(reads.values()), 'read')} ({same} with the same answer, "
             f"{reads.get(compare_results.DIFFERENT, 0)} different), {some(sum(updates.values()), 'update')} "
             f"({updates.get(compare_results.UPDATE_OK, 0)} accepted on both)")
    if summary["state_divergence"]:
        text += "; an update took effect on one store only"
    elif summary["state_doubt"]:
        text += "; an update may have changed something else on one store than on the other"
    check = summary.get("state_check")
    if check and "error" in check:
        text += "; the count per graph could not be made"
    elif check:
        differing = check["only_a"] + check["only_b"] + check["different"]
        text += "; count per graph: " + (f"differs in {some(differing, 'graph')}" if differing
                                         else "the same in every graph")
    return text


def report(state_dir):
    path = os.path.join(state_dir, "windows.jsonl")
    try:
        with open(path, encoding="utf-8") as handle:
            windows = [json.loads(line) for line in handle if line.strip()]
    except OSError as exc:
        sys.exit(f"{path}: {exc.strerror}")
    reads, updates, unlike = collections.Counter(), collections.Counter(), collections.Counter()
    for window in windows:
        reads.update(window.get("reads", {}))
        updates.update(window.get("updates", {}))
        unlike.update(window.get("baseline_unlike_live_store", {}))
    print(f"Windows   : {len(windows)}"
          + (f", from {windows[0]['window']['from']} to {windows[-1]['window']['before']}" if windows else ""))
    print(f"Requests  : {sum(window.get('requests', 0) for window in windows)}")
    for title, counts, order in (("Reads", reads, compare_results.READ_ORDER),
                                 ("Updates", updates, compare_results.UPDATE_ORDER)):
        total = sum(counts.values())
        print(f"{title:<10}: {total}")
        for name in order:
            if counts.get(name):
                print(f"  {name:<40} {counts[name]:>8}  {100.0 * counts[name] / total:5.1f}%")
    left_out = sum(window.get("refused_updates_left_out") or 0 for window in windows)
    unknown = sum(window.get("updates_without_captured_status") or 0 for window in windows)
    print(f"Left out  : updates that the live store refused: {left_out}; replayed without a recorded status: "
          f"{unknown}")
    for name, count in sorted(unlike.items()):
        print(f"Baseline unlike the live store: {name}: {count}")
    unfinished = [window["window"]["from"] for window in windows if window.get("unfinished")]
    if unfinished:
        print(f"Not finished: the window from {unfinished[0]}"
              + (f" and {len(unfinished) - 1} more" if len(unfinished) > 1 else "")
              + "; from there on the two stores may hold different data")
    diverged = next((window for window in windows if window.get("state_divergence")), None)
    if diverged:
        cause = diverged["state_divergence"]
        print(f"Diverged  : in the window from {diverged['window']['from']}, update #{cause.get('seq')} "
              f"({cause.get('_id')}) {cause.get('cause')}; from there on the two stores hold different data")
    doubted = next((window for window in windows if window.get("state_doubt")), None)
    if doubted:
        cause = doubted["state_doubt"]
        print(f"In doubt  : in the window from {doubted['window']['from']}, update #{cause.get('seq')} "
              f"({cause.get('_id')}) {cause.get('cause')}")
    checks = [(window["window"], window["state_check"]) for window in windows if window.get("state_check")]
    if checks:
        window, check = checks[-1]
        differing = None if "error" in check else check["only_a"] + check["only_b"] + check["different"]
        print(f"Per graph : {len(checks)} counts; the last one, after the window to {window['before']}, "
              + ("could not be made" if differing is None
                 else "found the same count in every graph" if not differing
                 else f"found a difference in {some(differing, 'graph')} ({check['only_a']} on the baseline "
                      f"only, {check['only_b']} on the candidate only, {check['different']} with another count)"))
    seconds = collections.Counter()
    for window in windows:
        seconds.update({side: spent for side, spent in window.get("replay_seconds", {}).items() if spent})
    if seconds:
        print("Replay    : " + ", ".join(f"{side} {seconds[side]:.1f} s" for side in ("baseline", "candidate")))


def main(argv=None):
    args = parse_args(argv)
    if args.report:
        return report(args.state)
    if threading.current_thread() is not threading.main_thread():  # only the main thread can set a handler
        return run(args)
    # docker stop and systemd send SIGTERM: leave the way Ctrl-C does, so that
    # a replay that is running is asked to stop and keeps its answers
    previous = signal.signal(signal.SIGTERM, lambda signum, frame: sys.exit(128 + signum))
    try:
        return run(args)
    finally:
        signal.signal(signal.SIGTERM, signal.SIG_DFL if previous is None else previous)


def run(args):
    if not args.baseline or not args.candidate:
        sys.exit("--baseline and --candidate: give the SPARQL endpoints of both stores")
    if args.window < 1 or args.lag < 0:
        sys.exit("--window: give 1 second or more; --lag: 0 or more")
    options = {"baseline": side_options(args.baseline_options, "--baseline-options"),
               "candidate": side_options(args.candidate_options, "--candidate-options")}
    os.makedirs(args.state, exist_ok=True)
    state_path = os.path.join(args.state, "state.json")
    windows_path = os.path.join(args.state, "windows.jsonl")
    work = os.path.join(args.state, "work")
    requests = os.path.join(work, "requests.jsonl")
    results = {side: os.path.join(work, side + ".jsonl") for side in ("baseline", "candidate")}
    settings = {"baseline": args.baseline, "candidate": args.candidate, "es": args.es, "index": args.index,
                "service": args.service, "reads_only": args.reads_only}

    if os.path.exists(state_path):
        state = read_json(state_path)
        changed = [name for name in SAME_SETTINGS if state.get(name) != settings[name]]
        if changed:
            sys.exit(f"{state_path} was made with another --{changed[0].replace('_', '-')} "
                     f"({state.get(changed[0])!r}); use a new folder for another comparison")
        if args.from_timestamp and replay_sparql.iso_millis(
                replay_sparql.parse_timestamp(args.from_timestamp, now(), "--from")) != state["from"]:
            sys.exit(f"{state_path} follows the traffic from {state['from']} and goes on at {state['next']}; "
                     f"leave --from out, or use a new folder")
    else:
        if not args.from_timestamp:
            sys.exit("--from: say where the first window starts (the moment the data of both stores was copied)")
        start = replay_sparql.iso_millis(replay_sparql.parse_timestamp(args.from_timestamp, now(), "--from"))
        state = dict(settings, version=1, next=start, windows=0, in_progress=None, diverged=None)
        state["from"] = start
        write_json(state_path, state)
    until = replay_sparql.parse_timestamp(args.until, now(), "--until") if args.until else None

    def finish(summary):
        """Record a window and move on to the next one."""
        if state["diverged"]:
            summary["after_divergence_in_window"] = state["diverged"]
        elif summary.get("state_divergence") or summary.get("unfinished"):
            state["diverged"] = summary["window"]["from"]
        if last_window(windows_path) != summary["window"]["from"]:  # not twice, after a stop between the two writes
            append_line(windows_path, summary)
        state.update(next=summary["window"]["before"], windows=state["windows"] + 1, in_progress=None)
        write_json(state_path, state)
        if args.keep_files and os.path.isdir(work):
            kept = os.path.join(args.state, "kept", summary["window"]["from"].replace(":", ""))
            os.makedirs(os.path.dirname(kept), exist_ok=True)
            shutil.rmtree(kept, ignore_errors=True)
            os.replace(work, kept)
        shutil.rmtree(work, ignore_errors=True)
        print(window_line(summary), flush=True)

    def replay_on(side, window):
        """Replay the frozen list on one store; stops the run when the store did not take it."""
        started = time.monotonic()
        code = run_replay(["--queries-file", requests, "--target", settings[side], "--results-file", results[side],
                           *options[side]], os.path.join(work, side + ".log"))
        if code == 0:
            return time.monotonic() - started
        if args.reads_only:
            state["in_progress"] = None
            write_json(state_path, state)
            sys.exit(f"The replay on the {side} did not finish the window from {window['from']} (exit {code}; its "
                     f"output is in {work}). Reads change no store: run again, and the window is taken again.")
        if os.path.exists(results[side]):  # written from the first request on
            sys.exit(f"The replay on the {side} stopped part way through the window from {window['from']} "
                     f"(exit {code}; its output is in {work}). The two stores may no longer hold the same data: "
                     f"seed both again and start in a new folder, or go on with --accept-unfinished.")
        if side == "baseline":
            state["in_progress"] = None
            write_json(state_path, state)
            sys.exit(f"The baseline did not take the window from {window['from']} (exit {code}; the output of "
                     f"the replay is in {work}). Nothing was sent to either store; run again to go on.")
        sys.exit(f"The candidate did not take the window from {window['from']} (exit {code}; the output of the "
                 f"replay is in {work}). The baseline has the updates of that window: run again when the "
                 f"candidate answers, and the window goes to the candidate alone.")

    def compare_window(window, list_meta, seconds):
        baseline, baseline_meta = compare_results.load(results["baseline"])
        candidate, candidate_meta = compare_results.load(results["candidate"])
        result = compare_results.compare(baseline, candidate, baseline_meta, candidate_meta)
        summary = dict(window=window, **summarize(result, baseline, list_meta, args.max_differences))
        summary["replay_seconds"] = seconds
        if args.state_check_every > 0 and (state.get("windows_with_requests", 0) + 1) % args.state_check_every == 0:
            try:
                summary["state_check"] = compare_stores.brief(compare_stores.compare(
                    compare_stores.graph_counts(args.baseline), compare_stores.graph_counts(args.candidate)))
            except compare_stores.CheckFailed as exc:
                summary["state_check"] = {"error": type(exc).__name__}
        state["windows_with_requests"] = state.get("windows_with_requests", 0) + 1
        finish(summary)
        return summary

    done = 0
    pending = state.get("in_progress")
    if pending:
        window = pending["window"]
        seconds = pending.get("seconds", {})
        files = os.path.exists(requests) and os.path.exists(results["baseline"])
        if pending.get("stage") == "candidate" and files and not os.path.exists(results["candidate"]):
            # the baseline has this window, the candidate was not reached
            seconds["candidate"] = replay_on("candidate", window)
            compare_window(window, read_meta(requests), seconds)
            done += 1
        elif pending.get("stage") == "compare" and files and os.path.exists(results["candidate"]):
            compare_window(window, read_meta(requests), seconds)
            done += 1
        elif args.reads_only or (pending.get("stage") == "baseline" and not os.path.exists(results["baseline"])):
            state["in_progress"] = None  # no update was sent: the window is taken again
            write_json(state_path, state)
        elif args.accept_unfinished:
            finish({"window": window, "requests": 0, "unfinished": True})
        else:
            sys.exit(f"The window from {window['from']} was not finished: one store may have received updates the "
                     f"other has not. Seed both again and start in a new folder, or go on with "
                     f"--accept-unfinished; every later difference may then come from this window.")

    while args.max_windows is None or done < args.max_windows:
        start = replay_sparql.parse_timestamp(state["next"], now(), "state.json")
        end = start + timedelta(seconds=args.window)
        if until is not None:
            if start >= until:
                print(f"Reached --until {replay_sparql.iso_millis(until)}.")
                break
            end = min(end, until)
        wait = (end + timedelta(seconds=args.lag) - now()).total_seconds()
        if wait > 0:
            if not args.follow:
                print(f"The next window ends at {replay_sparql.iso_millis(end)}, less than {args.lag} s ago: "
                      f"stopping. Run again later, or with --follow.")
                break
            time.sleep(min(wait, 60))
            continue
        window = {"from": replay_sparql.iso_millis(start), "before": replay_sparql.iso_millis(end)}
        shutil.rmtree(work, ignore_errors=True)
        os.makedirs(work)
        export = ["--es", args.es, "--service", args.service, "--from", window["from"], "--before", window["before"],
                  "--export-queries", requests, "--skip-refused-updates"]
        export += ["--index", args.index] if args.index else []
        export += ["--reads-only"] if args.reads_only else []
        code = run_replay(export, os.path.join(work, "export.log"))
        if code:
            sys.exit(f"Could not fetch the requests of the window from {window['from']} (exit {code}; see "
                     f"{os.path.join(work, 'export.log')}). Nothing was sent to either store.")
        list_meta = read_meta(requests)
        if not list_meta.get("requests"):
            finish({"window": window, "requests": 0})
        else:
            state["in_progress"] = {"window": window, "stage": "baseline"}
            write_json(state_path, state)
            seconds = {"baseline": replay_on("baseline", window)}
            state["in_progress"] = {"window": window, "stage": "candidate", "seconds": seconds}
            write_json(state_path, state)
            seconds["candidate"] = replay_on("candidate", window)
            state["in_progress"] = {"window": window, "stage": "compare", "seconds": seconds}
            write_json(state_path, state)
            summary = compare_window(window, list_meta, seconds)
            if args.stop_on_divergence and summary["state_divergence"]:
                print("Stopping: an update took effect on one store only (--stop-on-divergence).")
                done += 1
                break
        done += 1
    print(f"{some(done, 'window')} done; the next one starts at {state['next']}. "
          f"Totals: nearline.py --state {args.state} --report")


def read_meta(path):
    """The header line of a request list."""
    with open(path, encoding="utf-8") as handle:
        return json.loads(handle.readline()).get("_meta", {})


if __name__ == "__main__":
    main()
