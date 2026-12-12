#!/usr/bin/env python3
"""Compare the answers of two replays of the same request list.

usage: compare_results.py BASELINE.jsonl CANDIDATE.jsonl [--examples N]
                          [--preview CHARS] [--json FILE]

Both files are ``--results-file`` outputs of replay_sparql.py. Requests are
matched on ``_id``; the two records of a match must carry the same query text.
Every matched read gets one verdict:

  identical                        same answer, term for term
  same values, different notation  equal once literals are compared by value
                                   (xsd:int vs xsd:integer, "+00:00" vs "Z", ...)
  same rows, different duplicates  equal as sets; one store returns a row more
                                   often than the other
  not comparable                   LIMIT/OFFSET without ORDER BY cut the result:
                                   which rows come back is up to the store
  not comparable                   one answer has as many rows as the row limit
                                   its store named (Virtuoso's X-SPARQL-MaxRows)
                                   and may be cut short, and the other one has
                                   more distinct rows or is at a row limit too.
                                   Two answers at the same limit are compared
                                   when the query has an ORDER BY of its own
  different                        the answers differ
  failed on ... only / on both     no usable answer (HTTP error, timeout, or a
                                   2xx response whose body is not an answer)
  not checked                      a record without an answer signature

Row order is never compared. Timings are reported only over the reads whose
answers are comparable on both sides, so that fast failures and empty answers
do not flatter a store. When the two replays sent the scope of some reads
differently (--pad-scope, --pad-graphs, --scope-encoding), a second table
covers those reads alone.

An update that reaches one store only (it failed on the other, or it is missing
from the other file) changes what later reads see. The report names the first
such update and says how many differing reads come after it. It also names
the first update that a replay with --union-default-graph had to send without
that parameter: from there on the two stores may hold different data.
"""

import argparse
import collections
import json
import os
import sys
from datetime import datetime

import answers

IDENTICAL = "identical"
NOTATION = "same values, different notation"
DUPLICATES = "same rows, different duplicates"
UNORDERED = "not comparable (LIMIT without ORDER BY)"
ROW_LIMIT = "not comparable (at a store's row limit)"
DIFFERENT = "different"
FAILED_BOTH = "failed on both"
FAILED_BASELINE = "failed on baseline only"
FAILED_CANDIDATE = "failed on candidate only"
NOT_CHECKED = "not checked"
UPDATE_OK = "accepted on both"

COMPARABLE = (IDENTICAL, NOTATION, DUPLICATES)
READ_ORDER = (IDENTICAL, NOTATION, DUPLICATES, UNORDERED, ROW_LIMIT, DIFFERENT,
              FAILED_CANDIDATE, FAILED_BASELINE, FAILED_BOTH, NOT_CHECKED)
UPDATE_ORDER = (UPDATE_OK, FAILED_CANDIDATE, FAILED_BASELINE, FAILED_BOTH)


def load(path):
    records, meta = collections.OrderedDict(), None
    with open(path, encoding="utf-8") as handle:
        for number, line in enumerate(handle, 1):
            line = line.strip()
            if not line:
                continue
            try:
                item = json.loads(line)
            except ValueError as exc:
                sys.exit(f"{path}: line {number} is not JSON: {exc}")
            if "_meta" in item:
                meta = item["_meta"]  # header line: what was replayed, against what
                continue
            key = item.get("_id") or f"seq-{item.get('seq', number)}"
            if key in records:
                sys.exit(f"{path}: request {key!r} occurs more than once "
                         f"(line {number}); cannot match the two files")
            records[key] = item
    return records, meta


def failed(record):
    if "error_class" in record:
        return bool(record["error_class"])
    status = record.get("status")  # results file written by an older version
    return record.get("error") is not None or status is None or not 200 <= status < 300


def is_update(record):
    return record.get("kind") == "update"


def verdict(base, cand):
    base_failed, cand_failed = failed(base), failed(cand)
    if base_failed and cand_failed:
        return FAILED_BOTH
    if base_failed:
        return FAILED_BASELINE
    if cand_failed:
        return FAILED_CANDIDATE
    if is_update(base):
        return UPDATE_OK
    if not base.get("answer") or not cand.get("answer"):
        return NOT_CHECKED
    if base["answer"] != cand["answer"]:
        return DIFFERENT
    if base["answer"] == "boolean":
        return IDENTICAL if base.get("boolean") == cand.get("boolean") else DIFFERENT
    if base["strict_hash"] == cand["strict_hash"]:
        return IDENTICAL
    if base["value_hash"] == cand["value_hash"]:
        return NOTATION
    if base["set_hash"] == cand["set_hash"]:
        return DUPLICATES
    cut = answers.result_cut(base.get("sparql"))
    base_limit, cand_limit = answers.at_row_limit(base), answers.at_row_limit(cand)
    if base_limit is not None and cand_limit is not None:
        # Each store may have cut its answer, and which rows it kept is up to
        # the store. Not when the query orders its rows and both stopped at
        # the same limit: the cut comes after the ordering (seen on Virtuoso
        # 1.3.1), so the two answers compare like those to that query with
        # that LIMIT.
        if base_limit != cand_limit or not answers.own_order(base.get("sparql")):
            return ROW_LIMIT
    elif base_limit is not None or cand_limit is not None:
        # One store may have cut its answer short: Virtuoso stops at its row
        # limit and answers HTTP 200. The rows it returned are then rows of
        # the whole answer. So when the other answer is whole and the two
        # stores agree, it has more distinct rows: with fewer, or with as many
        # that are not the same, the stores differ whether the cut happened or
        # not.
        short, other = (base, cand) if base_limit is not None else (cand, base)
        if other["distinct_rows"] > short["distinct_rows"]:
            return ROW_LIMIT
        if cut is None:
            return DIFFERENT
        # the other answer is whole unless a LIMIT of the query itself cut it
        whole = (not cut["inner"] and cut["offset"] == 0 and cut["limit"] is not None
                 and other["rows"] < cut["limit"])
        return DIFFERENT if whole else UNORDERED
    if cut is None:
        return DIFFERENT
    if cut["inner"]:
        return UNORDERED  # a cut inside a subquery: the row counts say nothing about it
    if base["rows"] != cand["rows"]:
        return DIFFERENT
    whole_result = cut["offset"] == 0 and cut["limit"] is not None and base["rows"] < cut["limit"]
    return DIFFERENT if whole_result else UNORDERED


def sent_scope(record, meta=None):
    """How the scope of a read was changed before it was sent: (padding, encoding),
    each None when that part was sent as captured. The header of the results file
    says how many graphs were added, from which file, and in which encoding."""
    meta = meta or {}
    graphs = meta.get("pad_graphs")
    padding = (meta.get("pad_scope"), graphs and os.path.basename(graphs)) if record.get("padded") else None
    encoding = (meta.get("scope_encoding") or "rewritten") if record.get("scope") == "rewritten" else None
    return padding, encoding


def timing(pairs):
    """Totals and nearest-rank percentiles of (baseline ms, candidate ms) pairs; None without pairs."""
    if not pairs:
        return None

    def summary(values):
        ordered = sorted(values)
        return {"total_ms": sum(ordered), "median_ms": answers.percentile(ordered, 0.5),
                "p95_ms": answers.percentile(ordered, 0.95), "max_ms": ordered[-1]}
    return {"reads": len(pairs), "baseline": summary([base for base, _ in pairs]),
            "candidate": summary([cand for _, cand in pairs])}


def in_flight(records):
    """How many requests a replay had in flight on average: the time spent in
    requests divided by the time from the first request to the end of the
    last; None when the records do not say when they were sent."""
    spans = []
    for record in records:
        try:
            start = datetime.fromisoformat(record["replayed_at"].replace("Z", "+00:00")).timestamp()
            spans.append((start, start + record["duration_ms"] / 1000))
        except (KeyError, TypeError, AttributeError, ValueError):
            return None
    if not spans:
        return None
    wall = max(end for _, end in spans) - min(start for start, _ in spans)
    return sum(end - start for start, end in spans) / wall if wall > 0 else None


def describe(record):
    if failed(record):
        detail = record.get("error") or record.get("body_error") or ""
        return "%s [%s] %s" % (record.get("error_class") or "error", record.get("status"),
                               " ".join(str(detail).split())[:90])
    if record.get("answer") == "boolean":
        return "boolean %s" % str(record.get("boolean")).lower()
    if record.get("answer"):
        limit = answers.at_row_limit(record)
        return "%s %s (%s distinct)%s" % (record.get("rows"), record["answer"], record.get("distinct_rows"),
                                          "" if limit is None else ", at the store's row limit of %d" % limit)
    if record.get("answer_skipped"):
        return "answer not checked: %s" % record["answer_skipped"]
    return "ok"


def same_counts(base, cand):
    """Whether two answers have as many rows, and as many distinct ones."""
    return (base.get("answer") == cand.get("answer") and base.get("rows") is not None
            and (base.get("rows"), base.get("distinct_rows")) == (cand.get("rows"), cand.get("distinct_rows")))


def first_candidate_only_update(baseline, candidate):
    """The first successful update that is only in the candidate file, with the
    key of the first matched request after it (None if there is none)."""
    pending = None
    for key, record in candidate.items():
        if key not in baseline:
            if pending is None and is_update(record) and not failed(record):
                pending = record
        elif pending is not None:
            return pending, key
    return pending, None


def compare(baseline, candidate, baseline_meta=None, candidate_meta=None):
    matched = [key for key in baseline if key in candidate]
    for key in matched:
        if baseline[key].get("sparql") != candidate[key].get("sparql"):
            sys.exit(f"request {key!r} has a different query text in the two files; "
                     f"they were not replayed from the same list")
    result = {
        "baseline_requests": len(baseline),
        "candidate_requests": len(candidate),
        "matched": len(matched),
        "only_in_baseline": len(baseline) - len(matched),
        "only_in_candidate": len(candidate) - len(matched),
        "files_hold_updates": any(is_update(record) for side in (baseline, candidate) for record in side.values()),
        "reads": collections.Counter(),
        "updates": collections.Counter(),
        "state_divergence": None,
        "different_after_divergence": 0,
        # an update from which the stores may hold different data, before any that makes it certain
        "state_doubt": None,
        "different_after_doubt": 0,
        "examples": collections.defaultdict(list),
        "timing": None,
        "timing_other_scope": None,
        "baseline_errors": collections.Counter(),
        "candidate_errors": collections.Counter(),
        # answers that have as many rows as the row limit their store named, by that limit
        "baseline_row_limits": collections.Counter(),
        "candidate_row_limits": collections.Counter(),
    }
    # A candidate-only update after the last matched request cannot affect anything
    # compared here; extra_update_before is then None and nothing is flagged.
    extra_update, extra_update_before = first_candidate_only_update(baseline, candidate)
    # A request of an unknown kind may be a write, so every replay sends it
    # alone and over a new connection, whatever --concurrency and --keep-alive
    # say. When the two replays differ in one of those, such a request was
    # still sent the same way on both sides, and timing it with the reads would
    # water down what the difference does to them.
    at_a_time = [(meta or {}).get("concurrency") or 1 for meta in (baseline_meta, candidate_meta)]
    kept_open = [bool((meta or {}).get("keep_alive")) for meta in (baseline_meta, candidate_meta)]
    untimed_kinds = ("other",) if at_a_time[0] != at_a_time[1] or kept_open[0] != kept_open[1] else ()
    result["untimed_alone"] = 0
    timed, timed_other_scope = [], []
    sequence = []
    for key, base in baseline.items():
        if key not in candidate:
            if result["state_divergence"] is None and is_update(base) and not failed(base):
                result["state_divergence"] = {
                    "cause": "was replayed on the baseline only (it is not in the candidate file)",
                    "seq": base.get("seq"), "_id": key}
            continue
        cand = candidate[key]
        if result["state_divergence"] is None and key == extra_update_before:
            result["state_divergence"] = {
                "cause": "was replayed on the candidate only (it is not in the baseline file)",
                "seq": extra_update.get("seq"), "_id": extra_update.get("_id"), "file": "candidate"}
        outcome = verdict(base, cand)
        update = is_update(base)
        (result["updates"] if update else result["reads"])[outcome] += 1
        for side, record in (("baseline_errors", base), ("candidate_errors", cand)):
            if failed(record):
                result[side][record.get("error_class") or "error"] += 1
        for side, record in (("baseline_row_limits", base), ("candidate_row_limits", cand)):
            if not update and not failed(record) and answers.at_row_limit(record) is not None:
                result[side][answers.at_row_limit(record)] += 1
        if update and outcome in (FAILED_BASELINE, FAILED_CANDIDATE) and result["state_divergence"] is None:
            result["state_divergence"] = {"cause": outcome, "seq": base.get("seq"), "_id": key}
        if (update and outcome == UPDATE_OK and result["state_divergence"] is None
                and result["state_doubt"] is None):
            # Accepted, but a replay could not give it the parameter that makes
            # Oxigraph read all graphs. An Oxigraph then read nothing where the
            # request names no graphs, and what another store did with such a
            # request is its own: Virtuoso keeps a WITH or USING in force for
            # the operations that follow it.
            noted = [(side, record["union_note"]) for side, record in (("baseline", base), ("candidate", cand))
                     if record.get("union_note")]
            if noted:
                parameter = f"without the parameter that makes Oxigraph read all graphs ({noted[0][1]})"
                if len(noted) == 1:
                    cause = (f"went to the {noted[0][0]} store {parameter}, so it can have changed something "
                             f"else there than on the other store")
                else:
                    cause = (f"went to both stores {parameter}. When only one of the two is an Oxigraph, it can "
                             f"have changed something else there")
                result["state_doubt"] = {"cause": cause, "seq": base.get("seq"), "_id": key,
                                         "sides": [side for side, _ in noted]}
        if not update and outcome == DIFFERENT:
            result["different_after_divergence"] += bool(result["state_divergence"])
            result["different_after_doubt"] += bool(result["state_doubt"])
        untimed = not update and base.get("kind") in untimed_kinds
        if untimed:
            result["untimed_alone"] += 1
        elif not update and outcome in COMPARABLE:
            if base.get("duration_ms") is not None and cand.get("duration_ms") is not None:
                timed.append((base["duration_ms"], cand["duration_ms"]))
                if sent_scope(base, baseline_meta) != sent_scope(cand, candidate_meta):
                    timed_other_scope.append(timed[-1])
        sequence.append((update, outcome, None if untimed else base.get("duration_ms"),
                         None if untimed else cand.get("duration_ms")))
        if outcome not in (IDENTICAL, UPDATE_OK):
            result["examples"][outcome].append((base, cand))
    result["sequence"] = sequence
    result["baseline_in_flight"] = in_flight(baseline.values())
    result["candidate_in_flight"] = in_flight(candidate.values())
    result["timing"] = timing(timed)
    if len(timed_other_scope) < len(timed):
        # the other reads were sent with the same scope in both runs; these show
        # what the change of scope costs
        result["timing_other_scope"] = timing(timed_other_scope)
    return result


def timeline_rows(sequence, blocks):
    """Per block of consecutive matched requests: the two stores on the reads with
    comparable answers, and how many updates the block holds. A ratio that moves
    after a block with updates points at a store that reads slower once written to."""
    if blocks <= 0 or not sequence:
        return []
    size = -(-len(sequence) // blocks)
    rows = []
    for start in range(0, len(sequence), size):
        block = sequence[start:start + size]
        pairs = [(base, cand) for update, outcome, base, cand in block
                 if not update and outcome in COMPARABLE and base is not None and cand is not None]
        rows.append({
            "first": start + 1, "last": start + len(block),
            "updates": sum(1 for update, *_ in block if update),
            "comparable_reads": len(pairs),
            "other_reads": sum(1 for update, outcome, *_ in block if not update and outcome not in COMPARABLE),
            "baseline_median_ms": answers.percentile(sorted(base for base, _ in pairs), 0.5) if pairs else None,
            "candidate_median_ms": answers.percentile(sorted(cand for _, cand in pairs), 0.5) if pairs else None,
        })
    return rows


def print_counts(title, counts, order):
    total = sum(counts.values())
    print(f"\n{title}: {total}")
    for name in order:
        if counts.get(name):
            print(f"  {name:<40} {counts[name]:>8}  {100.0 * counts[name] / total:5.1f}%")


def summarize_headers(headers, width=120):
    """The headers of a results file on one line, each cut to ``width`` characters."""
    if not headers:
        return "none"
    return "; ".join(h if len(h) <= width else h[:width - 1] + "…" for h in headers)


def same_headers(first, second):
    """Whether two recorded header lists ('Name: value') hold the same headers:
    names in any case, in any order (a replay sends each name once)."""
    def key(headers):
        return sorted((name.strip().lower(), value.strip())
                      for name, _, value in (h.partition(":") for h in headers))
    return key(first) == key(second)


def print_report(args, result):
    print("Answer comparison")
    print("=================")
    lists, at_a_time, kept_open, sent_headers = [], [], [], []
    for side in ("baseline", "candidate"):
        meta = result.get(f"{side}_meta") or {}
        sent_headers.append(meta.get("headers"))  # None: written before the headers were recorded
        lists.append(meta.get("request_list"))
        encoding = meta.get("scope_encoding")
        encoding = f"scope written as {encoding}" if encoding not in (None, "from") else None
        padding = meta.get("pad_scope")
        if padding:
            padding = f"scope padded with {padding} graphs" + (
                f" from {meta['pad_graphs']}" if meta.get("pad_graphs") else "")
        at_a_time.append(meta.get("concurrency") or 1)  # files written before the option existed: sequential
        load = None
        if at_a_time[-1] > 1:
            load = f"up to {at_a_time[-1]} requests at a time"
            if result.get(f"{side}_in_flight") is not None:
                load += f", {result[f'{side}_in_flight']:.1f} in flight on average"
        kept_open.append(bool(meta.get("keep_alive")))
        connections = "reads over connections kept open" if kept_open[-1] else None
        all_graphs = ("requests that name no graphs sent with Oxigraph's parameter to read all graphs"
                      if meta.get("union_default_graph") else None)
        details = ", ".join(str(part) for part in (meta.get("label"), meta.get("target"), encoding, padding, load,
                                                   connections, all_graphs) if part)
        print(f"{side.capitalize():<10}: {getattr(args, side)} ({result[f'{side}_requests']} requests"
              + (f"; {details}" if details else "") + ")")
    if all(lists) and lists[0] != lists[1]:
        print("Warning   : the two files were not replayed from the same request list")
    if at_a_time[0] != at_a_time[1]:
        print(f"Note      : the two replays ran with a different number of requests at a time "
              f"({at_a_time[0]} and {at_a_time[1]}). The timing tables show what that does to each read.")
    if result.get("untimed_alone"):
        one = result["untimed_alone"] == 1
        print(f"Note      : {result['untimed_alone']} request{'' if one else 's'} of an unknown kind "
              f"{'is' if one else 'are'} left out of the timing tables: a replay sends such a request alone and "
              f"over a new connection, so the settings that differ here do not apply to it.")
    if kept_open[0] != kept_open[1]:
        print("Note      : one replay sent its reads over connections kept open, the other over a new connection "
              "per request. The timing tables show what that does to each read.")
    if None in sent_headers:
        # a file written before the headers were recorded: what that replay sent is not known
        for side, headers in zip(("baseline", "candidate"), sent_headers):
            if headers:
                print(f"Note      : the {side} replay sent headers ({summarize_headers(headers)}); the other file "
                      f"does not record what its replay sent.")
    elif not same_headers(*sent_headers):
        shown = [summarize_headers(headers) for headers in sent_headers]
        print(f"Note      : the two replays sent different headers (baseline: {shown[0]}; candidate: {shown[1]}).")
    unchecked = [side for side in ("baseline", "candidate")
                 if (result.get(f"{side}_meta") or {}).get("answer_check") is False]
    if unchecked:
        print(f"Note      : the {' and the '.join(unchecked)} replay ran with --no-answer-check. A read needs an "
              f"answer signature on both sides to be compared and timed here.")
    print(f"Matched   : {result['matched']} (only in baseline: {result['only_in_baseline']}, "
          f"only in candidate: {result['only_in_candidate']})")
    if not result["matched"]:
        print("\nNo request occurs in both files; were they replayed from the same list?")
        return
    print_counts("Reads", result["reads"], READ_ORDER)
    print_counts("Updates", result["updates"], UPDATE_ORDER)

    for side in ("baseline", "candidate"):
        limits = result.get(f"{side}_row_limits")
        if limits:
            total = sum(limits.values())
            print(f"\nRow limit: {total} answer{'' if total == 1 else 's'} of the {side} "
                  f"{'has' if total == 1 else 'have'} as many rows as the row limit the store named, and may be "
                  f"cut short ("
                  + ", ".join(f"{count} at a limit of {limit} rows" for limit, count in sorted(limits.items()))
                  + ").")

    divergence, doubt = result["state_divergence"], result.get("state_doubt")
    different = result["reads"].get(DIFFERENT, 0)
    if doubt:
        print(f"\nState: update #{doubt['seq']} ({doubt['_id']}) {doubt['cause']}. "
              f"From there on the two stores may hold different data;")
        print(f"  {result['different_after_doubt']} of the {different} differing reads "
              f"come after it and may be a consequence.")
    if divergence:
        where = " of the candidate file" if divergence.get("file") == "candidate" else ""
        print(f"\nState: update #{divergence['seq']}{where} ({divergence['_id']}) {divergence['cause']}. "
              f"From there on the two stores hold different data;")
        print(f"  {result['different_after_divergence']} of the {different} differing reads "
              f"come after it and may be a consequence.")
    elif doubt:
        pass
    elif different and not result.get("files_hold_updates", True):
        print("\nState: neither file contains updates. The differing reads come from the data the stores held "
              "when the runs started, for example after writes made between the two runs.")
    elif different:
        print("\nState: no update took effect on one store only before the reads compared here, "
              "so the differing reads are not explained by a missed write.")

    tables = ((result["timing"], "Timing over the {} reads with comparable answers (identical, same values, same rows):"),
              (result.get("timing_other_scope"), "Of those, the {} reads whose scope was sent differently in the "
                                                 "two replays:"))
    for timing, title in tables:
        if not timing:
            continue
        base, cand = timing["baseline"], timing["candidate"]
        print("\n" + title.format(timing["reads"]))
        print(f"  {'':<8} {'baseline':>12} {'candidate':>12} {'ratio':>7}")
        for label, key in (("total", "total_ms"), ("median", "median_ms"), ("p95", "p95_ms"), ("max", "max_ms")):
            ratio = cand[key] / base[key] if base[key] else float("inf")
            print(f"  {label:<8} {base[key]:>10.1f}ms {cand[key]:>10.1f}ms {ratio:>6.1f}x")

    rows = result.get("timeline") or []
    if len(rows) > 1:
        print(f"\nTimeline over the matched requests, {len(rows)} blocks "
              f"(medians of the reads with comparable answers):")
        print(f"  {'requests':>15} {'updates':>8} {'reads':>7} {'other':>6} {'baseline':>11} {'candidate':>11} {'ratio':>7}")
        for row in rows:
            span = f"{row['first']}-{row['last']}"
            base, cand = row["baseline_median_ms"], row["candidate_median_ms"]
            if base is None:
                cells = f"{'-':>11} {'-':>11} {'-':>7}"
            else:
                ratio = f"{cand / base:.1f}x" if base else "-"
                cells = f"{base:>9.1f}ms {cand:>9.1f}ms {ratio:>7}"
            print(f"  {span:>15} {row['updates']:>8} {row['comparable_reads']:>7} {row['other_reads']:>6} {cells}")

    for label, key in (("baseline", "baseline_errors"), ("candidate", "candidate_errors")):
        if result[key]:
            print(f"\nFailures on {label} by kind: "
                  + ", ".join(f"{name}={count}" for name, count in sorted(result[key].items())))

    if args.examples:
        for name in dict.fromkeys(READ_ORDER[1:] + UPDATE_ORDER[1:]):
            pairs = result["examples"].get(name)
            if not pairs:
                continue
            seen = set()
            print(f"\nExamples: {name}")
            shown = 0
            for base, cand in pairs:
                marker = (base.get("kind"), describe(base), describe(cand))
                if marker in seen:
                    continue  # show distinct symptoms rather than the same one N times
                seen.add(marker)
                print(f"  #{base.get('seq')} {base.get('_id')}")
                print(f"    baseline : {describe(base)}")
                print(f"    candidate: {describe(cand)}"
                      + ("  (same count, other values)" if name == DIFFERENT and same_counts(base, cand) else ""))
                if args.preview:
                    print(f"    query    : {' '.join(str(base.get('sparql', '')).split())[:args.preview]}")
                shown += 1
                if shown >= args.examples:
                    break


def as_json(result):
    out = dict(result)
    for key in ("reads", "updates", "baseline_errors", "candidate_errors",
                "baseline_row_limits", "candidate_row_limits"):
        out[key] = dict(result[key])
    out["examples"] = {
        name: [{"seq": base.get("seq"), "_id": base.get("_id"),
                "baseline": describe(base), "candidate": describe(cand)}
               for base, cand in pairs]
        for name, pairs in result["examples"].items()}
    return out


def main():
    parser = argparse.ArgumentParser(
        description="Compare the answers recorded by two replays of the same request list.")
    parser.add_argument("baseline", help="results file of the reference store (JSONL)")
    parser.add_argument("candidate", help="results file of the store under test (JSONL)")
    parser.add_argument("--examples", type=int, default=5,
                        help="distinct examples to print per verdict (default: 5, 0 = none)")
    parser.add_argument("--preview", type=int, default=200,
                        help="characters of the query to show with each example "
                             "(default: 200, 0 = do not print query text)")
    parser.add_argument("--timeline-blocks", type=int, default=20,
                        help="number of consecutive blocks of requests in the timeline "
                             "(default: 20, 0 = no timeline)")
    parser.add_argument("--json", default=None,
                        help="also write the comparison, with every non-identical request, to this file")
    args = parser.parse_args()
    baseline, baseline_meta = load(args.baseline)
    candidate, candidate_meta = load(args.candidate)
    result = compare(baseline, candidate, baseline_meta, candidate_meta)
    result["baseline_meta"], result["candidate_meta"] = baseline_meta, candidate_meta
    result["timeline"] = timeline_rows(result.pop("sequence"), args.timeline_blocks)
    print_report(args, result)
    if args.json:
        with open(args.json, "w", encoding="utf-8") as handle:
            json.dump(as_json(result), handle, indent=1)
        print(f"\nFull comparison written to {args.json}")


if __name__ == "__main__":
    main()
