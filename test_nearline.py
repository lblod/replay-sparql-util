#!/usr/bin/env python3
"""Tests for the windows of replay_sparql.py, for nearline.py and for compare_stores.py."""

import contextlib
import hashlib
import http.server
import io
import json
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import urllib.parse
from unittest import mock

import compare_results
import compare_stores
import nearline
import replay_sparql
import test_answers as base

HERE = os.path.dirname(os.path.abspath(__file__))
COUNT_ALL = "SELECT (COUNT(*) AS ?x) WHERE { GRAPH ?g { ?s ?p ?o } }"


def insert(graph, subject, predicate="a", verb="INSERT"):
    return "%s DATA { GRAPH <http://g/%s> { <http://s/%s> <http://p/%s> 1 } }" % (verb, graph, subject, predicate)


def hit(second, sparql, status=200, millis=0):
    """A captured request that started at 11:52 and so many seconds."""
    source = {"event": {"start": "2026-10-14T11:52:%02d.%03dZ" % (second, millis)},
              "http": {"request": {"method": "POST", "sparql": sparql}}}
    if status is not None:
        source["http"]["response"] = {"status_code": status}
    return {"_id": "es-%d" % second if not millis else "es-%d-%d" % (second, millis), "_source": source}


class Capture(http.server.BaseHTTPRequestHandler):
    """Elasticsearch as the tool uses it; it returns the hits of its server
    that started inside the range a search asks for."""

    def log_message(self, *args):
        pass

    def reply(self, payload):
        body = json.dumps(payload).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_DELETE(self):
        self.rfile.read(int(self.headers.get("Content-Length", 0)))
        self.reply({"succeeded": True})

    def do_POST(self):
        body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
        if "/_pit" in self.path:
            return self.reply({"id": "pit-1"})
        request = json.loads(body)
        self.server.searches.append(request)
        bounds = next(part["range"]["event.start"] for part in request["query"]["bool"]["filter"] if "range" in part)
        chosen = []
        for item in self.server.hits:
            started = item["_source"]["event"]["start"]
            if (started >= bounds.get("gte", "") and ("lt" not in bounds or started < bounds["lt"])
                    and ("lte" not in bounds or started <= bounds["lte"])):
                chosen.append(item)
        start = request.get("search_after", [0])[0]
        page = chosen[start:start + request["size"]]
        self.reply({"hits": {"hits": [dict(item, sort=[start + number]) for number, item in enumerate(page, 1)]}})


class Store(http.server.BaseHTTPRequestHandler):
    """A SPARQL endpoint with a memory, which its server holds: INSERT DATA and
    DELETE DATA of one triple in one graph, the count of all triples, the count
    per graph and the count per predicate of a graph."""

    def log_message(self, *args):
        pass

    def answer(self, status, body=b"", headers=()):
        self.send_response(status)
        self.send_header("Content-Type", base.JSON)
        for name, value in headers:
            self.send_header(name, value)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def counted(self, text, counts, variable):
        """A page of (name, count) rows, cut at the row limit of the store."""
        store = self.server
        limit, offset = (int(number) for number in re.search(r"LIMIT (\d+) OFFSET (\d+)", text).groups())
        if store.shifty and offset:
            offset -= 1  # as when a graph was added while the pages were read
        page = sorted(counts.items())[offset:offset + min(limit, store.max_rows or limit)]
        headers = [("X-SPARQL-MaxRows", str(store.max_rows))] if len(page) == store.max_rows else []
        rows = [{variable: base.iri(name), "n": base.lit(str(count))} for name, count in page]
        self.answer(200, base.select(rows, (variable, "n")), headers)

    def do_POST(self):
        fields = urllib.parse.parse_qs(self.rfile.read(int(self.headers.get("Content-Length", 0))).decode())
        store = self.server
        if "update" in fields:
            text = fields["update"][0]
            store.arrived.set()
            store.release.wait(30)
            with store.lock:
                store.updates.append(text)
                parts = re.fullmatch(r"(INSERT|DELETE) DATA \{ GRAPH <([^>]+)> \{ (.+) \} \}", text)
                if text.startswith("WITH") and not store.refuse:
                    return self.answer(200)  # taken, and nothing changes
                if not parts or (store.refuse and store.refuse in text):
                    return self.answer(400, ("NOPE " + text).encode())
                triples = store.graphs.setdefault(parts.group(2), set())
                (triples.add if parts.group(1) == "INSERT" else triples.discard)(parts.group(3))
            return self.answer(200)
        text = fields["query"][0]
        with store.lock:
            graphs = {graph: set(triples) for graph, triples in store.graphs.items() if triples}
        one_graph = re.search(r"GRAPH <([^>]+)>", text)
        if "GROUP BY ?g" in text:
            self.counted(text, {graph: len(triples) for graph, triples in graphs.items()}, "g")
        elif "GROUP BY ?p" in text:
            predicates = {}
            for triple in graphs.get(one_graph.group(1), ()):
                name = triple.split()[1].strip("<>")
                predicates[name] = predicates.get(name, 0) + 1
            self.counted(text, predicates, "p")
        elif one_graph:
            self.answer(200, base.select([{"n": base.lit(str(len(graphs.get(one_graph.group(1), ()))))}], ("n",)))
        else:
            self.answer(200, base.select([{"x": base.lit(str(sum(len(triples) for triples in graphs.values())))}]))


class StoreServer(base.QuietServer):
    def __init__(self, port=0):
        super().__init__(("127.0.0.1", port), Store)
        self.graphs = {}  # graph: the triples in it, as text
        self.updates = []  # every update that came in, accepted or not
        self.refuse = None  # an update that holds this text gets HTTP 400
        self.max_rows = None  # the store's own row limit
        self.shifty = False  # pages overlap
        self.lock = threading.Lock()
        self.arrived = threading.Event()  # an update has come in
        self.release = threading.Event()  # updates are answered
        self.release.set()

    @property
    def url(self):
        return "http://127.0.0.1:%d/sparql" % self.server_address[1]


def free_port():
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        return probe.getsockname()[1]


class Case(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = folder.name
        self.capture = self.serve(base.QuietServer(("127.0.0.1", 0), Capture))
        self.capture.hits, self.capture.searches = [], []
        self.es = "http://127.0.0.1:%d" % self.capture.server_address[1]

    def serve(self, server):
        threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.02}, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        return server

    def path(self, *names):
        return os.path.join(self.folder, *names)

    def lines(self, *names):
        with open(self.path(*names), encoding="utf-8") as handle:
            return [json.loads(line) for line in handle]

    def text(self, *names):
        with open(self.path(*names), encoding="utf-8") as handle:
            return handle.read()


class Windows(Case):
    """What replay_sparql.py needs to take the capture window after window."""

    def tool(self, *arguments):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--es", self.es, *arguments]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        return output.getvalue()

    def exported(self, *arguments):
        output = self.tool("--export-queries", self.path("list.jsonl"), *arguments)
        lines = self.lines("list.jsonl")
        return output, lines[0]["_meta"], lines[1:]

    def test_before_leaves_its_moment_out_and_until_takes_it(self):
        self.capture.hits = [hit(second, COUNT_ALL) for second in (1, 2, 3, 4)]
        _, meta, requests = self.exported("--from", "2026-10-14T11:52:01", "--before", "2026-10-14T11:52:03")
        self.assertEqual([request["_id"] for request in requests], ["es-1", "es-2"])
        self.assertEqual(meta["source"]["before"], "2026-10-14T11:52:03.000Z")
        self.assertNotIn("until", meta["source"])
        self.assertIn({"range": {"event.start": {"lt": "2026-10-14T11:52:03.000Z",
                                                 "gte": "2026-10-14T11:52:01.000Z"}}},
                      self.capture.searches[0]["query"]["bool"]["filter"])
        output, meta, requests = self.exported("--from", "2026-10-14T11:52:01", "--until", "2026-10-14T11:52:03")
        self.assertEqual([request["_id"] for request in requests], ["es-1", "es-2", "es-3"])
        self.assertEqual(meta["source"]["until"], "2026-10-14T11:52:03.000Z")
        self.assertNotIn("before", meta["source"])
        self.assertIn("event.start <= 2026-10-14T11:52:03.000Z", output)

    def test_windows_that_follow_each_other_share_no_request(self):
        self.capture.hits = [hit(1, COUNT_ALL), hit(2, COUNT_ALL), hit(2, COUNT_ALL, millis=1), hit(3, COUNT_ALL)]
        found = []
        for start, end in (("11:52:00", "11:52:02"), ("11:52:02", "11:52:04")):
            output, _, requests = self.exported("--from", "2026-10-14T" + start, "--before", "2026-10-14T" + end)
            self.assertIn("event.start < 2026-10-14T%s.000Z" % end, output)
            found.append([request["_id"] for request in requests])
        self.assertEqual(found, [["es-1"], ["es-2", "es-2-1", "es-3"]])

    def test_two_ends_or_a_file_with_a_window_are_refused(self):
        with self.assertRaises(SystemExit) as stopped:
            self.tool("--until", "1h", "--before", "1h", "--export-queries", self.path("list.jsonl"))
        self.assertIn("give one of them", str(stopped.exception.code))
        with open(self.path("own.jsonl"), "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"sparql": COUNT_ALL}) + "\n")
        with self.assertRaises(SystemExit) as stopped:
            self.tool("--queries-file", self.path("own.jsonl"), "--before", "1h", "--target", "http://127.0.0.1:1/")
        self.assertIn("--before: not possible with --queries-file", str(stopped.exception.code))

    def test_the_status_of_the_capture(self):
        def status(value):
            return replay_sparql.captured_status({"http": {"response": {"status_code": value}}})
        self.assertEqual([status(value) for value in (200, "404", "٣", "2.0", "", None, True, 4.0, [200])],
                         [200, 404, None, None, None, None, None, None, None])
        self.assertIsNone(replay_sparql.captured_status({}))
        self.assertIsNone(replay_sparql.captured_status({"http": {"response": "200"}}))

    def test_refused_updates_are_left_out_on_request(self):
        self.capture.hits = [hit(1, insert(1, 1), status=204), hit(2, insert(1, 2), status=400),
                             hit(3, insert(1, 3), status=None), hit(4, COUNT_ALL, status=500),
                             hit(5, insert(1, 5), status="409")]
        output, meta, requests = self.exported("--from", "2026-10-14T11:52:00", "--before", "2026-10-14T11:53:00",
                                               "--skip-refused-updates")
        self.assertEqual([(request["_id"], request["captured_status"]) for request in requests],
                         [("es-1", 204), ("es-3", None), ("es-4", 500)])
        self.assertIn("http.response.status_code", self.capture.searches[0]["_source"])
        self.assertIn("Refused updates: left out 2 of 4 updates, which the store they were captured on did not "
                      "accept (HTTP 400: 1, HTTP 409: 1); 1 have no recorded status and were kept", output)
        self.assertEqual((meta["requests"], meta["refused_updates_left_out"],
                          meta["updates_without_captured_status"]), (3, 2, 1))
        output, meta, requests = self.exported("--from", "2026-10-14T11:52:00", "--before", "2026-10-14T11:53:00")
        self.assertEqual(len(requests), 5)
        self.assertNotIn("Refused updates", output)
        self.assertNotIn("refused_updates_left_out", meta)
        self.assertNotIn("updates_without_captured_status", meta)

    def test_nothing_refused_says_so_without_a_list_of_statuses(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(2, COUNT_ALL, status=400)]
        output, meta, _ = self.exported("--from", "2026-10-14T11:52:00", "--before", "2026-10-14T11:53:00",
                                        "--skip-refused-updates")
        self.assertIn("Refused updates: left out 0 of 1 updates, which the store they were captured on did not "
                      "accept\n", output)
        self.assertEqual((meta["requests"], meta["refused_updates_left_out"],
                          meta["updates_without_captured_status"]), (2, 0, 0))

    def test_the_status_travels_with_the_request(self):
        store = self.serve(StoreServer())
        self.capture.hits = [hit(1, insert(1, 1), status=201), hit(2, COUNT_ALL, status=None)]
        self.exported("--from", "2026-10-14T11:52:00", "--before", "2026-10-14T11:53:00")
        self.tool("--queries-file", self.path("list.jsonl"), "--target", store.url,
                  "--results-file", self.path("results.jsonl"))
        records = self.lines("results.jsonl")[1:]
        self.assertEqual([(record["_id"], record["captured_status"], record["status"]) for record in records],
                         [("es-1", 201, 200), ("es-2", None, 200)])
        again = replay_sparql.load_queries_file(self.path("results.jsonl"))
        self.assertEqual([request["captured_status"] for request in again], [201, None])


class NearLine(Case):
    def setUp(self):
        super().setUp()
        self.baseline, self.candidate = self.serve(StoreServer()), self.serve(StoreServer())

    def arguments(self, *more, baseline=None, candidate=None, start="2026-10-14T11:52:00",
                  until="2026-10-14T11:52:08"):
        return ["--state", self.path("state"), "--es", self.es, "--baseline", baseline or self.baseline.url,
                "--candidate", candidate or self.candidate.url, "--until", until, "--window", "2",
                "--lag", "0", *(["--from", start] if start else []), *more]

    def run_it(self, *more, **settings):
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            nearline.main(self.arguments(*more, **settings))
        return output.getvalue()

    def stopped(self, *more, **settings):
        with self.assertRaises(SystemExit) as stopped:
            self.run_it(*more, **settings)
        return str(stopped.exception.code)

    def state(self):
        with open(self.path("state", "state.json"), encoding="utf-8") as handle:
            return json.load(handle)

    def windows(self):
        return self.lines("state", "windows.jsonl")

    def report(self):
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            nearline.main(["--state", self.path("state"), "--report"])
        return output.getvalue()

    def test_window_after_window(self):
        first, second, third = insert(1, 1), insert(1, 2), insert(2, 3)
        self.capture.hits = [hit(1, first), hit(1, COUNT_ALL, millis=500), hit(2, second),
                             hit(3, insert(9, 9), status=400), hit(3, COUNT_ALL, millis=500), hit(6, third),
                             hit(7, COUNT_ALL)]
        output = self.run_it()
        self.assertEqual(self.baseline.updates, [first, second, third])  # each once, in order, without the refused one
        self.assertEqual(self.candidate.updates, [first, second, third])
        windows = self.windows()
        self.assertEqual([(window["window"]["from"][11:19], window["window"]["before"][11:19], window["requests"])
                          for window in windows],
                         [("11:52:00", "11:52:02", 2), ("11:52:02", "11:52:04", 2), ("11:52:04", "11:52:06", 0),
                          ("11:52:06", "11:52:08", 2)])
        self.assertEqual([window.get("reads") for window in windows],
                         [{compare_results.IDENTICAL: 1}, {compare_results.IDENTICAL: 1}, None,
                          {compare_results.IDENTICAL: 1}])
        self.assertEqual(windows[0]["updates"], {compare_results.UPDATE_OK: 1})
        self.assertEqual([window.get("refused_updates_left_out") for window in windows], [0, 1, None, 0])
        self.assertEqual(windows[0]["differences"], [])
        self.assertIsNone(windows[0]["state_divergence"])
        self.assertEqual(windows[0]["baseline_unlike_live_store"], {})
        self.assertEqual(sorted(windows[0]["replay_seconds"]), ["baseline", "candidate"])
        state = self.state()
        self.assertEqual((state["next"], state["windows"], state["in_progress"], state["diverged"]),
                         ("2026-10-14T11:52:08.000Z", 4, None, None))
        self.assertFalse(os.path.exists(self.path("state", "work")))
        self.assertFalse(os.path.exists(self.path("state", "kept")))
        self.assertIn("2026-10-14T11:52:00.000Z to 2026-10-14T11:52:02.000Z: 2 requests, 1 read (1 with the same "
                      "answer, 0 different), 1 update (1 accepted on both)\n", output)
        self.assertIn("2026-10-14T11:52:04.000Z to 2026-10-14T11:52:06.000Z: 0 requests\n", output)
        self.assertIn("4 windows done; the next one starts at 2026-10-14T11:52:08.000Z.", output)
        for name in ("windows.jsonl", "state.json"):  # nothing of a request's text is kept
            kept = self.text("state", name)
            for word in ("INSERT", "SELECT", "http://s/", "http://g/", "NOPE"):
                self.assertNotIn(word, kept)
        # a second run has nothing left to do, and sends nothing
        output = self.run_it(start=None)
        self.assertIn("Reached --until 2026-10-14T11:52:08.000Z.", output)
        self.assertIn("0 windows done", output)
        self.assertEqual((len(self.baseline.updates), len(self.windows())), (3, 4))
        report = self.report()
        self.assertIn("Windows   : 4, from 2026-10-14T11:52:00.000Z to 2026-10-14T11:52:08.000Z\n", report)
        self.assertIn("Requests  : 6\n", report)
        self.assertIn("Reads     : 3\n", report)
        self.assertRegex(report, r"  identical +3  100\.0%\n")
        self.assertRegex(report, r"Updates   : 3\n  accepted on both +3  100\.0%\n")
        self.assertIn("Left out  : updates that the live store refused: 1; replayed without a recorded status: 0\n",
                      report)
        self.assertNotIn("Diverged", report)
        self.assertNotIn("Not finished", report)

    def test_max_windows_and_going_on_later(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(3, insert(1, 2)), hit(5, insert(1, 3))]
        output = self.run_it("--max-windows", "1")
        self.assertIn("1 window done; the next one starts at 2026-10-14T11:52:02.000Z.", output)
        self.assertEqual(len(self.baseline.updates), 1)
        self.run_it("--max-windows", "2", start=None)
        self.assertEqual((len(self.baseline.updates), len(self.candidate.updates), len(self.windows())), (3, 3, 3))

    def test_until_ends_the_last_window(self):
        self.capture.hits = [hit(6, insert(1, 1)), hit(7, insert(1, 2))]
        handler = signal.getsignal(signal.SIGTERM)
        self.run_it(until="2026-10-14T11:52:07")
        self.assertIs(signal.getsignal(signal.SIGTERM), handler)  # as it was before the run
        self.assertEqual([window["window"]["before"][11:19] for window in self.windows()],
                         ["11:52:02", "11:52:04", "11:52:06", "11:52:07"])
        self.assertEqual((self.baseline.updates, self.candidate.updates), ([insert(1, 1)], [insert(1, 1)]))
        self.assertEqual(self.state()["next"], "2026-10-14T11:52:07.000Z")

    def test_reads_only_changes_neither_store(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(1, COUNT_ALL, millis=500)]
        self.run_it("--reads-only")
        self.assertEqual((self.baseline.updates, self.candidate.updates), ([], []))
        self.assertEqual((self.windows()[0]["requests"], self.windows()[0]["updates"]), (1, {}))

    def test_an_update_that_only_one_store_takes(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(3, insert(1, 2)), hit(5, COUNT_ALL), hit(7, COUNT_ALL)]
        self.candidate.refuse = "http://s/2"
        output = self.run_it("--keep-files")
        windows = self.windows()
        self.assertEqual(windows[1]["updates"], {compare_results.FAILED_CANDIDATE: 1})
        self.assertEqual((windows[1]["state_divergence"]["_id"], windows[1]["state_divergence"]["cause"]),
                         ("es-3", compare_results.FAILED_CANDIDATE))
        self.assertEqual(sum(windows[1]["candidate_failures"].values()), 1)
        difference, = windows[1]["differences"]
        self.assertEqual((difference["_id"], difference["kind"], difference["verdict"], difference["query"]),
                         ("es-3", "update", compare_results.FAILED_CANDIDATE,
                          hashlib.sha256(insert(1, 2).encode()).hexdigest()[:16]))
        self.assertEqual((difference["baseline"], difference["candidate"]["status"]), ({"status": 200}, 400))
        self.assertEqual(sorted(difference["candidate"]), ["error", "status"])
        self.assertEqual(windows[2]["reads"], {compare_results.DIFFERENT: 1})
        self.assertEqual((windows[2]["differences"][0]["baseline"], windows[2]["differences"][0]["candidate"]),
                         ({"status": 200, "rows": 1, "distinct_rows": 1}, {"status": 200, "rows": 1, "distinct_rows": 1}))
        self.assertNotIn("after_divergence_in_window", windows[1])
        self.assertEqual([window["after_divergence_in_window"] for window in windows[2:]],
                         ["2026-10-14T11:52:02.000Z"] * 2)
        self.assertEqual(self.state()["diverged"], "2026-10-14T11:52:02.000Z")
        self.assertIn("1 update (0 accepted on both); an update took effect on one store only\n", output)
        for word in ("NOPE", "INSERT", "http://s/"):  # not the store's message, which holds the text
            self.assertNotIn(word, self.text("state", "windows.jsonl"))
        self.assertIn("NOPE", self.text("state", "kept", "2026-10-14T115202.000Z", "candidate.jsonl"))
        report = self.report()
        self.assertIn("Diverged  : in the window from 2026-10-14T11:52:02.000Z, update #1 (es-3) failed on "
                      "candidate only; from there on the two stores hold different data", report)
        self.assertRegex(report, r"  different +2  100\.0%\n")

    def test_an_update_that_may_have_done_something_else(self):
        two = ("WITH <http://g/1> INSERT { ?s <http://p/b> 2 } WHERE { ?s ?p ?o } ; "
               "INSERT { GRAPH <http://g/2> { ?s <http://p/b> 3 } } WHERE { ?s ?p ?o }")
        self.capture.hits = [hit(1, two), hit(3, COUNT_ALL)]
        output = self.run_it("--candidate-options", "--union-default-graph", "--stop-on-divergence")
        windows = self.windows()
        self.assertEqual(len(windows), 4)  # a doubt does not stop the run
        self.assertIsNone(windows[0]["state_divergence"])
        self.assertEqual((windows[0]["state_doubt"]["_id"], windows[0]["state_doubt"]["sides"]), ("es-1", ["candidate"]))
        self.assertIn("1 update (1 accepted on both); an update may have changed something else on one store than "
                      "on the other\n", output)
        self.assertIsNone(self.state()["diverged"])
        self.assertRegex(self.report(), r"In doubt  : in the window from 2026-10-14T11:52:00.000Z, update #1 \(es-1\) "
                                        r"went to the candidate store without the parameter")

    def test_stop_on_divergence(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(3, insert(1, 2)), hit(5, COUNT_ALL)]
        self.baseline.refuse = "http://s/1"
        output = self.run_it("--stop-on-divergence")
        self.assertIn("Stopping: an update took effect on one store only (--stop-on-divergence).", output)
        self.assertIn("1 window done; the next one starts at 2026-10-14T11:52:02.000Z.", output)
        window, = self.windows()
        self.assertEqual(window["baseline_unlike_live_store"],
                         {"update that the live store accepted failed on the baseline": 1})
        self.assertIn("Baseline unlike the live store: update that the live store accepted failed on the baseline: 1",
                      self.report())

    def test_a_read_the_live_store_refused(self):
        self.capture.hits = [hit(1, COUNT_ALL, status=500), hit(1, COUNT_ALL, status=None, millis=500)]
        self.run_it("--max-windows", "1")
        self.assertEqual(self.windows()[0]["baseline_unlike_live_store"],
                         {"read that the live store refused was accepted on the baseline": 1})

    def test_differences_are_capped(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(1, COUNT_ALL, millis=100), hit(1, insert(2, 1), millis=200),
                             hit(1, COUNT_ALL, millis=300), hit(1, COUNT_ALL, millis=400)]
        self.candidate.refuse = "http://s/1"
        self.run_it("--max-windows", "1", "--max-differences", "2")
        window = self.windows()[0]
        self.assertEqual([(difference["seq"], difference["kind"]) for difference in window["differences"]],
                         [(1, "update"), (2, "select")])  # in the order of the requests, whatever their outcome
        self.assertEqual(window["differences_not_listed"], 3)

    def test_a_candidate_that_is_not_there_gets_the_window_later(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(1, COUNT_ALL, millis=500), hit(3, insert(1, 2))]
        port = free_port()
        absent = "http://127.0.0.1:%d/sparql" % port
        message = self.stopped(candidate=absent)
        self.assertIn("The candidate did not take the window from 2026-10-14T11:52:00.000Z", message)
        self.assertIn("the window goes to the candidate alone", message)
        self.assertEqual(self.baseline.updates, [insert(1, 1)])
        self.assertEqual(self.state()["in_progress"]["stage"], "candidate")
        self.assertFalse(os.path.exists(self.path("state", "windows.jsonl")))
        self.assertIn("The candidate did not take", self.stopped(candidate=absent, start=None))  # the same again
        self.assertEqual(self.baseline.updates, [insert(1, 1)])
        late = self.serve(StoreServer(port))
        self.run_it(candidate=absent, start=None)
        self.assertEqual(self.baseline.updates, [insert(1, 1), insert(1, 2)])  # the first window not twice
        self.assertEqual(late.updates, [insert(1, 1), insert(1, 2)])
        windows = self.windows()
        self.assertEqual((len(windows), windows[0]["reads"], windows[0]["updates"]),
                         (4, {compare_results.IDENTICAL: 1}, {compare_results.UPDATE_OK: 1}))
        self.assertEqual(sorted(windows[0]["replay_seconds"]), ["baseline", "candidate"])
        self.assertIsNone(self.state()["diverged"])

    def test_a_baseline_that_is_not_there_sends_nothing(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        port = free_port()
        absent = "http://127.0.0.1:%d/sparql" % port
        message = self.stopped(baseline=absent)
        self.assertIn("The baseline did not take the window from 2026-10-14T11:52:00.000Z", message)
        self.assertIn("Nothing was sent to either store", message)
        self.assertEqual(self.candidate.updates, [])
        self.assertIsNone(self.state()["in_progress"])
        late = self.serve(StoreServer(port))
        self.run_it(baseline=absent, start=None)
        self.assertEqual((late.updates, self.candidate.updates), ([insert(1, 1)], [insert(1, 1)]))

    def stop_part_way(self, side):
        """Makes the replay on one store stop after it has begun."""
        real = nearline.run_replay

        def replay(arguments, log):
            if "--results-file" in arguments and getattr(self, side).url in arguments:
                with open(arguments[arguments.index("--results-file") + 1], "w", encoding="utf-8") as handle:
                    handle.write(json.dumps({"_meta": {}}) + "\n")
                return 143
            return real(arguments, log)
        return mock.patch.object(nearline, "run_replay", replay)

    def test_a_window_that_stopped_part_way_stops_the_run(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(3, insert(1, 2)), hit(5, COUNT_ALL)]
        with self.stop_part_way("candidate"):
            message = self.stopped()
        self.assertIn("The replay on the candidate stopped part way through the window from "
                      "2026-10-14T11:52:00.000Z (exit 143", message)
        self.assertIn("may no longer hold the same data", message)
        self.assertEqual((self.baseline.updates, self.candidate.updates), ([insert(1, 1)], []))
        message = self.stopped(start=None)
        self.assertIn("The window from 2026-10-14T11:52:00.000Z was not finished", message)
        self.assertEqual(self.baseline.updates, [insert(1, 1)])  # nothing more was sent
        output = self.run_it("--accept-unfinished", start=None)
        self.assertIn("2026-10-14T11:52:00.000Z to 2026-10-14T11:52:02.000Z: not finished, left as it is\n", output)
        windows = self.windows()
        self.assertEqual((windows[0]["unfinished"], len(windows)), (True, 4))
        self.assertEqual([window.get("after_divergence_in_window") for window in windows],
                         [None] + ["2026-10-14T11:52:00.000Z"] * 3)
        self.assertEqual(windows[2]["reads"], {compare_results.DIFFERENT: 1})
        self.assertEqual((self.baseline.updates, self.candidate.updates),
                         ([insert(1, 1), insert(1, 2)], [insert(1, 2)]))
        self.assertIn("Not finished: the window from 2026-10-14T11:52:00.000Z; from there on the two stores may "
                      "hold different data", self.report())

    def test_a_baseline_that_stopped_part_way_stops_the_run_too(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        with self.stop_part_way("baseline"):
            message = self.stopped()
        self.assertIn("The replay on the baseline stopped part way", message)
        self.assertEqual(self.candidate.updates, [])
        self.assertEqual(self.state()["in_progress"]["stage"], "baseline")
        self.assertIn("was not finished", self.stopped(start=None))

    def test_reads_only_takes_an_unfinished_window_again(self):
        self.capture.hits = [hit(1, COUNT_ALL), hit(1, insert(1, 1), millis=500)]
        with self.stop_part_way("candidate"):
            message = self.stopped("--reads-only")
        self.assertIn("The replay on the candidate did not finish the window from 2026-10-14T11:52:00.000Z", message)
        self.assertIn("the window is taken again", message)
        self.assertIsNone(self.state()["in_progress"])
        self.run_it("--reads-only", start=None)
        windows = self.windows()
        self.assertEqual((len(windows), windows[0]["reads"]), (4, {compare_results.IDENTICAL: 1}))
        self.assertIsNone(self.state()["diverged"])
        self.assertEqual((self.baseline.updates, self.candidate.updates), ([], []))

    def test_reads_only_after_a_stop_inside_a_window(self):
        self.capture.hits = [hit(1, COUNT_ALL)]
        real, calls = nearline.run_replay, []

        def replay(arguments, log):
            calls.append(arguments)
            if len(calls) == 3:  # the replay on the candidate: it has begun when the stop comes
                with open(arguments[arguments.index("--results-file") + 1], "w", encoding="utf-8") as handle:
                    handle.write(json.dumps({"_meta": {}}) + "\n")
                raise KeyboardInterrupt
            return real(arguments, log)
        with mock.patch.object(nearline, "run_replay", replay), self.assertRaises(KeyboardInterrupt):
            self.run_it("--reads-only")
        self.assertEqual(self.state()["in_progress"]["stage"], "candidate")
        self.assertTrue(os.path.exists(self.path("state", "work", "candidate.jsonl")))
        self.run_it("--reads-only", "--max-windows", "1", start=None)
        self.assertEqual(self.windows()[0]["reads"], {compare_results.IDENTICAL: 1})

    def test_a_window_is_recorded_once(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(3, insert(1, 2))]
        real = nearline.write_json

        def write(path, value):
            if value.get("windows") == 1:  # the line of the first window is written, the state is not yet
                raise KeyboardInterrupt
            real(path, value)
        with mock.patch.object(nearline, "write_json", write), self.assertRaises(KeyboardInterrupt):
            self.run_it()
        self.assertEqual((len(self.windows()), self.state()["in_progress"]["stage"]), (1, "compare"))
        self.run_it(start=None)
        self.assertEqual([window["window"]["from"][11:19] for window in self.windows()],
                         ["11:52:00", "11:52:02", "11:52:04", "11:52:06"])
        self.assertEqual((self.baseline.updates, self.candidate.updates), ([insert(1, 1), insert(1, 2)],) * 2)
        self.assertEqual(self.state()["windows"], 4)
        self.assertIsNone(nearline.last_window(self.path("nothing")))
        with open(self.path("long.jsonl"), "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"window": {"from": "a"}}) + "\n")
            handle.write(json.dumps({"window": {"from": "b"}, "padding": "x" * 200000}) + "\n\n")
        self.assertEqual(nearline.last_window(self.path("long.jsonl")), "b")

    def test_only_the_comparison_was_missing(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(1, COUNT_ALL, millis=500)]
        with mock.patch.object(compare_results, "compare", side_effect=KeyboardInterrupt), \
                self.assertRaises(KeyboardInterrupt):
            self.run_it()
        self.assertEqual(self.state()["in_progress"]["stage"], "compare")
        self.run_it("--max-windows", "1", start=None)
        self.assertEqual((self.baseline.updates, self.candidate.updates), ([insert(1, 1)], [insert(1, 1)]))
        self.assertEqual(self.windows()[0]["reads"], {compare_results.IDENTICAL: 1})

    def test_stopped_before_anything_was_sent(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        real, calls = nearline.run_replay, []

        def replay(arguments, log):
            calls.append(arguments)
            if len(calls) > 1:  # the list was made; the replay on the baseline never begins
                raise KeyboardInterrupt
            return real(arguments, log)
        with mock.patch.object(nearline, "run_replay", replay), self.assertRaises(KeyboardInterrupt):
            self.run_it()
        self.assertEqual(self.baseline.updates, [])
        self.assertEqual(self.state()["in_progress"]["stage"], "baseline")
        self.run_it(start=None)
        self.assertEqual((self.baseline.updates, self.candidate.updates), ([insert(1, 1)], [insert(1, 1)]))

    def test_a_capture_that_does_not_answer_sends_nothing(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        arguments = self.arguments()
        arguments[arguments.index("--es") + 1] = "http://127.0.0.1:%d" % free_port()
        with self.assertRaises(SystemExit) as stopped, contextlib.redirect_stdout(io.StringIO()):
            nearline.main(arguments)
        self.assertIn("Could not fetch the requests of the window from 2026-10-14T11:52:00.000Z",
                      str(stopped.exception.code))
        self.assertEqual((self.baseline.updates, self.state()["in_progress"]), ([], None))

    def test_a_folder_is_for_one_comparison(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        self.run_it("--max-windows", "1")
        other = self.serve(StoreServer())
        self.assertIn("was made with another --candidate", self.stopped(candidate=other.url, start=None))
        self.assertIn("was made with another --baseline", self.stopped(baseline=other.url, start=None))
        self.assertIn("was made with another --reads-only", self.stopped("--reads-only", start=None))
        self.assertIn("goes on at 2026-10-14T11:52:02.000Z; leave --from out",
                      self.stopped(start="2026-10-14T11:51:00"))
        self.run_it("--max-windows", "1")  # the same --from again is fine
        self.assertEqual((other.updates, len(self.windows())), ([], 2))

    def test_what_a_run_needs(self):
        with self.assertRaises(SystemExit) as stopped:
            nearline.main(["--state", self.path("state"), "--baseline", self.baseline.url])
        self.assertIn("--baseline and --candidate", str(stopped.exception.code))
        self.assertIn("--from: say where the first window starts", self.stopped(start=None))
        self.assertIn("--window: give 1 second or more", self.stopped("--window", "0"))
        self.assertIn("--candidate-options: --target is set by nearline.py itself",
                      self.stopped("--candidate-options", "--target http://127.0.0.1:1/"))
        self.assertIn("--baseline-options: --limit is set by nearline.py itself",
                      self.stopped("--baseline-options=--limit=3"))
        self.assertIn("--baseline-options: No closing quotation", self.stopped("--baseline-options", "--label 'a"))
        self.assertEqual(self.baseline.updates, [])
        with self.assertRaises(SystemExit) as stopped:
            nearline.main(["--state", self.path("nothing"), "--report"])
        self.assertIn("windows.jsonl", str(stopped.exception.code))

    def test_a_window_waits_until_it_is_old_enough(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            nearline.main(["--state", self.path("state"), "--es", self.es, "--baseline", self.baseline.url,
                           "--candidate", self.candidate.url, "--from", "10s", "--window", "5", "--lag", "600"])
        self.assertRegex(output.getvalue(), r"The next window ends at \S+, less than 600 s ago: stopping\.")
        self.assertIn("0 windows done", output.getvalue())
        self.assertEqual((self.baseline.updates, self.capture.searches), ([], []))
        self.assertFalse(os.path.exists(self.path("state", "windows.jsonl")))

    def test_follow_waits_for_the_window(self):
        self.capture.hits = []
        arguments = ["--state", self.path("state"), "--es", self.es, "--baseline", self.baseline.url,
                     "--candidate", self.candidate.url, "--from", "1s", "--window", "1", "--lag", "1"]
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            nearline.main(arguments)
        self.assertIn("0 windows done", output.getvalue())
        started = time.monotonic()
        with contextlib.redirect_stdout(output):
            nearline.main(arguments[:-6] + ["--window", "1", "--lag", "1", "--follow", "--max-windows", "1"])
        self.assertIn("1 window done", output.getvalue())
        self.assertGreater(time.monotonic() - started, 0.5)
        self.assertEqual(len(self.windows()), 1)

    def test_options_per_side_and_kept_files(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(1, COUNT_ALL, millis=500)]
        self.run_it("--max-windows", "1", "--keep-files", "--candidate-options", "--label 'the candidate' --timeout 7",
                    "--baseline-options", "--label replica")
        kept = ("state", "kept", "2026-10-14T115200.000Z")
        self.assertEqual(sorted(os.listdir(self.path(*kept))),
                         ["baseline.jsonl", "baseline.log", "candidate.jsonl", "candidate.log", "export.log",
                          "requests.jsonl"])
        self.assertEqual([self.lines(*kept, side + ".jsonl")[0]["_meta"]["label"] for side in ("baseline", "candidate")],
                         ["replica", "the candidate"])
        self.assertEqual(self.lines(*kept, "requests.jsonl")[0]["_meta"]["source"]["before"],
                         "2026-10-14T11:52:02.000Z")
        self.assertIn("SPARQL replay report", self.text(*kept, "candidate.log"))
        self.assertFalse(os.path.exists(self.path("state", "work")))

    def test_the_count_per_graph(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(3, insert(2, 2)), hit(5, insert(1, 3)), hit(7, insert(3, 4))]
        self.candidate.refuse = "http://g/2"
        output = self.run_it("--state-check-every", "2")
        windows = self.windows()
        self.assertEqual(["state_check" in window for window in windows], [False, True, False, True])
        self.assertEqual({name: windows[1]["state_check"][name] for name in ("graphs", "triples", "only_a", "only_b",
                                                                             "different")},
                         {"graphs": [2, 1], "triples": [2, 1], "only_a": 1, "only_b": 0, "different": 0})
        self.assertEqual(windows[1]["state_check"]["graphs_that_differ"], [compare_stores.hashed("http://g/2")])
        self.assertEqual(windows[3]["state_check"]["triples"], [4, 3])
        self.assertIn("; count per graph: differs in 1 graph\n", output)
        self.assertIn("Per graph : 2 counts; the last one, after the window to 2026-10-14T11:52:08.000Z, found a "
                      "difference in 1 graph (1 on the baseline only, 0 on the candidate only, 0 with another "
                      "count)", self.report())

    def test_the_count_per_graph_that_cannot_be_made(self):
        self.capture.hits = [hit(1, insert(1, 1)), hit(1, insert(2, 2), millis=500)]
        self.candidate.max_rows, self.candidate.shifty = 1, True
        output = self.run_it("--state-check-every", "1", "--max-windows", "1")
        self.assertEqual(self.windows()[0]["state_check"], {"error": "CheckFailed"})
        self.assertIn("2 updates (2 accepted on both); the count per graph could not be made\n", output)
        self.assertIn("Per graph : 1 counts; the last one, after the window to 2026-10-14T11:52:02.000Z, could not "
                      "be made", self.report())

    def test_the_count_per_graph_when_all_is_the_same(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        output = self.run_it("--state-check-every", "1", "--max-windows", "1")
        self.assertIn("; count per graph: the same in every graph\n", output)
        self.assertIn("found the same count in every graph", self.report())

    def test_sigterm_stops_the_replay_as_well(self):
        self.capture.hits = [hit(1, insert(1, 1))]
        self.baseline.release.clear()
        self.addCleanup(self.baseline.release.set)
        process = subprocess.Popen([sys.executable, "-B", os.path.join(HERE, "nearline.py"), *self.arguments()],
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.addCleanup(process.stdout.close)
        self.addCleanup(process.kill)
        self.assertTrue(self.baseline.arrived.wait(30))
        replays = base.child_processes(process.pid)
        self.assertEqual(len(replays), 1)
        process.send_signal(signal.SIGTERM)
        self.assertEqual(process.wait(15), 128 + signal.SIGTERM)
        deadline = time.monotonic() + 5
        while base.process_running(replays[0]) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertFalse(base.process_running(replays[0]))
        self.baseline.release.set()
        self.assertEqual(self.state()["in_progress"]["stage"], "baseline")
        self.assertIn("was not finished", self.stopped(start=None))
        self.assertEqual(self.candidate.updates, [])


class Stores(Case):
    def setUp(self):
        super().setUp()
        self.first, self.second = self.serve(StoreServer()), self.serve(StoreServer())
        for store in (self.first, self.second):
            store.graphs = {"http://g/%d" % number: {"<http://s/%d> <http://p/a> 1" % subject
                                                     for subject in range(number)} for number in range(1, 6)}

    def check(self, *arguments):
        """(exit status, what was printed, what went to stderr)"""
        output, errors, status = io.StringIO(), io.StringIO(), 0
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(errors):
            try:
                compare_stores.main([self.first.url, self.second.url, *arguments])
            except SystemExit as stopped:
                status = stopped.code
        return status, output.getvalue(), errors.getvalue()

    def test_the_same_data(self):
        status, output, _ = self.check("--label-a", "replica", "--label-b", "oxigraph")
        self.assertEqual(status, 0)
        self.assertIn("replica  : 15 triples in 5 graphs\noxigraph : 15 triples in 5 graphs\n", output)
        self.assertIn("The same count in every graph.", output)

    def test_what_differs(self):
        self.first.graphs["http://g/only-first"] = {"<http://s/1> <http://p/a> 1"}
        self.second.graphs["http://g/only-second"] = {"<http://s/1> <http://p/a> 1", "<http://s/2> <http://p/a> 1"}
        self.second.graphs["http://g/3"].add("<http://s/9> <http://p/b> 1")
        self.second.graphs["http://g/3"].add("<http://s/8> <http://p/b> 1")
        self.second.graphs["http://g/3"].discard("<http://s/0> <http://p/a> 1")
        for store in (self.first, self.second):
            store.graphs["http://g/3"].add("<http://s/7> <http://p/c> 1")
        status, output, _ = self.check("--explain", "1")
        self.assertEqual(status, 1)
        self.assertNotIn("http://p/c", output)  # the same on both
        self.assertIn("A : 17 triples in 6 graphs\nB : 19 triples in 6 graphs\n", output)
        self.assertIn("Only on A: 1 graph\n  http://g/only-first  1 / -\n", output)
        self.assertIn("Only on B: 1 graph\n  http://g/only-second  - / 2\n", output)
        self.assertIn("Another count: 1 graph\n  http://g/3  4 / 5\n", output)
        self.assertIn("Per predicate in http://g/3 (A / B):\n  http://p/a  3 / 2\n  http://p/b  0 / 2\n", output)
        self.assertIn("Different: 3 graphs.", output)
        self.second.graphs.pop("http://g/only-second")
        self.first.graphs.pop("http://g/only-first")
        self.assertIn("Different: 1 graph.", self.check()[1])
        self.assertNotIn("Per predicate", self.check()[1])
        self.second.graphs["http://g/only-second"] = {"<http://s/1> <http://p/a> 1", "<http://s/2> <http://p/a> 1"}
        self.first.graphs["http://g/only-first"] = {"<http://s/1> <http://p/a> 1"}
        status, output, _ = self.check("--explain", "1", "--redact", "--list", "0")
        self.assertEqual(status, 1)
        self.assertNotIn("http://", output)
        self.assertIn("Only on A: 1 graph\n  ... and 1 more\n", output)
        self.assertIn("Per predicate in %s (A / B):\n  %s  3 / 2\n" % (compare_stores.hashed("http://g/3"),
                                                                    compare_stores.hashed("http://p/a")), output)

    def test_a_row_limit_of_the_store_is_followed(self):
        self.first.max_rows = 2
        for page in ("10000", "3", "2", "1"):
            self.assertEqual(self.check("--page", page)[0], 0, page)
        self.assertEqual(compare_stores.graph_counts(self.first.url),
                         {"http://g/%d" % number: number for number in range(1, 6)})
        self.first.max_rows = 5  # as many as there are graphs: the page after it is empty
        self.assertEqual(len(compare_stores.graph_counts(self.first.url)), 5)

    def test_a_store_that_changes_between_pages(self):
        self.second.shifty = True
        status, output, errors = self.check("--page", "2")
        self.assertEqual(status, 2)
        self.assertIn("The check could not be done: %s returned 'http://g/2' on two pages" % self.second.url, errors)
        self.assertNotIn("The same count", output)

    def test_a_store_that_is_not_there(self):
        self.second.shutdown()
        self.second.server_close()
        status, _, errors = self.check("--timeout", "5")
        self.assertEqual(status, 2)
        self.assertIn("The check could not be done: " + self.second.url, errors)

    def test_graphs_that_virtuoso_fills_itself(self):
        for graph in ("http://www.openlinksw.com/schemas/virtrdf#", "http://localhost:8890/DAV/",
                      "urn:core:services:sparql"):
            self.first.graphs[graph] = {"<http://s/1> <http://p/a> 1"}
        status, output, _ = self.check()
        self.assertEqual(status, 0)
        self.assertIn("A : 15 triples in 5 graphs\n", output)
        self.assertIn("Left out: 3 graphs that Virtuoso fills itself and only one store has", output)
        status, output, _ = self.check("--all-graphs")
        self.assertEqual(status, 1)
        self.assertIn("Only on A: 3 graphs\n", output)
        # on both stores it is data like any other
        self.second.graphs["urn:core:services:sparql"] = set()
        self.second.graphs["http://localhost:8890/DAV/"] = {"<http://s/1> <http://p/a> 1", "<http://s/2> <http://p/a> 1"}
        status, output, _ = self.check()
        self.assertEqual(status, 1)
        self.assertIn("Left out: 2 graphs", output)
        self.assertIn("Another count: 1 graph\n  http://localhost:8890/DAV/  1 / 2\n", output)
        self.assertFalse(compare_stores.OWN_GRAPHS.fullmatch("http://localhost:8890/DAV/home"))

    def test_named_graphs_only(self):
        self.second.graphs["http://g/3"].add("<http://s/9> <http://p/b> 1")
        self.second.graphs["http://g/extra"] = {"<http://s/9> <http://p/b> 1"}
        status, output, _ = self.check("--graph", "http://g/1", "--graph", "http://g/2", "--graph", "http://g/none")
        self.assertEqual(status, 0)
        self.assertIn("A : 3 triples in 2 graphs\n", output)
        status, output, _ = self.check("--graph", "http://g/3", "--graph", "http://g/extra")
        self.assertEqual(status, 1)
        self.assertIn("Only on B: 1 graph\n  http://g/extra  - / 1\n", output)
        self.assertIn("Another count: 1 graph\n  http://g/3  3 / 4\n", output)
        for wrong in ("http://g/1> { ?s ?p ?o } } #", "http://g/ 1", 'http://g/"1', "http://g/{1}", "http://g/\\u0031"):
            with self.assertRaises(SystemExit) as stopped:
                compare_stores.main([self.first.url, self.second.url, "--graph", wrong])
            self.assertIn("is not an IRI", str(stopped.exception.code))

    def test_the_brief_outcome_names_no_graph(self):
        self.second.graphs["http://g/3"].add("<http://s/9> <http://p/b> 1")
        self.first.graphs["http://g/only-first"] = {"<http://s/1> <http://p/a> 1"}
        result = compare_stores.compare(compare_stores.graph_counts(self.first.url),
                                        compare_stores.graph_counts(self.second.url))
        self.assertFalse(compare_stores.same(result))
        brief = compare_stores.brief(result, examples=1)
        self.assertEqual(brief, {"graphs": [6, 5], "triples": [16, 16], "only_a": 1, "only_b": 0, "different": 1,
                                 "own_graphs_left_out": 0,
                                 "graphs_that_differ": [compare_stores.hashed("http://g/only-first")]})
        self.assertRegex(brief["graphs_that_differ"][0], r"^sha256:[0-9a-f]{16}$")


if __name__ == "__main__":
    unittest.main()
