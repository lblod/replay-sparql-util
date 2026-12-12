#!/usr/bin/env python3
"""Replay SPARQL queries logged in an Elasticsearch http-log index against a
SPARQL endpoint, in original order and one at a time unless ``--concurrency``
says otherwise, with timing statistics.

The script fetches all logged HTTP requests that:
  * come from the configured docker compose service
    (``fields.compose_service``, default ``virtuoso``),
  * carry a SPARQL query in ``http.request.sparql`` or ``url.query``,
  * started (``event.start``) no later than the moment this script started
    (or ``--until``), and, when ``--from`` is given, no earlier than that
    timestamp. A timestamp without an offset is read as UTC.

Requests are read from ``--index``. Without it, a replay with ``--from``
searches every index with prefix ``http-log-`` (the capture writes one per
day, and the window selects the requests); without ``--from`` only the most
recent of those indices is read.

Queries are replayed one by one (see ``--concurrency`` below for more at a
time), ordered by ``event.start``, against the
configured SPARQL endpoint (default ``http://virtuoso:8890/sparql``).
Requests that start with a SPARQL query form (SELECT/ASK/CONSTRUCT/DESCRIBE)
are sent as ``query=`` POSTs, updates (INSERT/DELETE/... and WITH-lead
updates) as ``update=`` POSTs.

At the end the script reports, per kind (SELECT and UPDATE): number of
queries and total duration; for the requests that succeeded the min, median,
average, 95th and 99th percentile and max duration; the failed requests by
kind with the time they took; and the 10 longest requests. Failed requests are
kept out of the duration figures: a fast rejection or a long timeout says
nothing about how long the store needs to answer.

Every answer to a read is also summarised as a signature (row count and
order-independent hashes, see answers.py) and written to ``--results-file``,
so that two replays can be compared with compare_results.py. A 2xx response
whose body cannot be read as an answer counts as an error.

With ``--queries-file`` the requests are read from a JSONL file instead of
Elasticsearch, for example the ``--results-file`` of an earlier run, so that
every store replays exactly the same list.

With ``--scope-encoding`` the graph scope of reads that carry a FROM list is
written in another way before they are sent (see scope.py), to measure how a
store handles the alternatives. With ``--pad-scope`` graphs that hold nothing
are added to those FROM lists, to measure what a longer scope costs by itself.

With ``--concurrency N`` up to N requests are in flight at a time, each sent
by its own worker process. Requests are still handed out in list order, and a
request that is not a read runs alone: it waits until every request before it
has been answered, and no other request starts until it is done. Every read
therefore sees the data it sees in a sequential replay, and the answers of the
two replays stay comparable. A new request starts when one has been answered,
so the replay shows how many requests the store answers per second and how
long each takes while others are in flight; it does not show how long a user
would have waited at a given rate of incoming requests.

With ``--keep-alive`` the reads of a process go over one connection that stays
open, as a proxy with a connection pool sends them, instead of over a new
connection per request. Updates, and requests of an unknown kind, still get a
new connection each.

With ``--union-default-graph`` a request that does not name the graphs it
reads carries the parameter that makes Oxigraph read all graphs, as Virtuoso
and QLever do without being asked (see scope.union_parameter).

When a store names the row limit of an answer in a header, as Virtuoso does
for an answer that has as many rows as its limit allows, the record keeps it:
such an answer may be cut short (see answers.at_row_limit).
"""

import argparse
import collections
import concurrent.futures
import concurrent.futures.process
import hashlib
import heapq
import http.client
import io
import json
import multiprocessing
import multiprocessing.connection
import os
import queue
import re
import select
import signal
import socket
import ssl
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

import answers
import scope

SELECT_KEYWORDS = {"select", "ask", "construct", "describe"}
# CONSTRUCT and DESCRIBE answers are graphs. Virtuoso can return them as JSON
# rows; other stores only as RDF, so N-Triples is offered as well.
GRAPH_ACCEPT = "application/sparql-results+json, application/n-triples"
UPDATE_KEYWORDS = {"insert", "delete", "clear", "drop", "load", "copy",
                   "move", "add", "create", "with"}

RELATIVE_FROM_RE = re.compile(r"^(\d+)([smhdw])$", re.IGNORECASE)
RELATIVE_FROM_UNITS = {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}

COMMENT_RE = re.compile(r"(?m)^[ \t]*#[^\n]*\n?")
PROLOGUE_RE = re.compile(r"(?is)\s*(?:BASE\s*<[^>]*>|PREFIX\s+\S*[ \t]*<[^>]*>)\s*")
FIRST_KEYWORD_RE = re.compile(r"\s*([A-Za-z]+)")


def first_keyword(sparql):
    """First keyword after comments and the prologue, lower-cased ('' if none)."""
    q = COMMENT_RE.sub("", sparql)
    while True:
        m = PROLOGUE_RE.match(q)
        if not m:
            break
        q = q[m.end():]
    m = FIRST_KEYWORD_RE.match(q)
    return m.group(1).lower() if m else ""


def classify(sparql):
    keyword = first_keyword(sparql)
    if keyword in UPDATE_KEYWORDS:
        return "update"
    if keyword in SELECT_KEYWORDS:
        return "select"
    return "other"


def es_json(es_url, method, path, body=None, params=None):
    url = es_url + path
    if params:
        url += "?" + urllib.parse.urlencode(params)
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url, data=data, method=method)
    if data is not None:
        req.add_header("Content-Type", "application/json")
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode())


def extract_sparql(src):
    """Extract the SPARQL query from a record, looking at
    ``http.request.sparql`` and ``url.query``."""
    request = src.get("http", {}).get("request", {})
    sparql = request.get("sparql") if isinstance(request, dict) else None
    if isinstance(sparql, list):
        sparql = "\n".join(part for part in sparql
                           if isinstance(part, str))
    elif isinstance(sparql, dict):
        # packetbeat sometimes logs the SPARQL as {content: ..., bytes: ...}
        sparql = sparql.get("content")
    if not sparql or not sparql.strip():
        query_string = src.get("url", {}).get("query")
        if isinstance(query_string, str) and query_string.strip():
            parsed = urllib.parse.parse_qs(query_string)
            for key in ("query", "update"):
                if key in parsed:
                    query_string = parsed[key][0]
                    break
            sparql = query_string
    return sparql


def captured_status(src):
    """The HTTP status the capture recorded for a request, or None."""
    response = src.get("http", {}).get("response", {})
    status = response.get("status_code") if isinstance(response, dict) else None
    if isinstance(status, str) and status.isascii() and status.isdigit():
        status = int(status)
    return status if isinstance(status, int) and not isinstance(status, bool) else None


def fetch_queries(es_url, index, service, cutoff_iso, page_size, from_iso=None,
                  before=False):
    """The captured requests up to the cutoff, in the order they started;
    with ``before`` the cutoff itself is left out, so that windows that
    follow each other share no request."""
    pit_id = es_json(es_url, "POST", f"/{index}/_pit",
                     params={"keep_alive": "10m"})["id"]
    event_start_range = {"lt" if before else "lte": cutoff_iso}
    if from_iso:
        event_start_range["gte"] = from_iso
    records = []
    search_after = None
    try:
        while True:
            body = {
                "size": page_size,
                "pit": {"id": pit_id, "keep_alive": "10m"},
                "query": {"bool": {
                    "filter": [
                        {"term": {"fields.compose_service.keyword": service}},
                        {"range": {"event.start": event_start_range}},
                    ],
                    "minimum_should_match": 1,
                    "should": [
                        {"exists": {"field": "http.request.sparql"}},
                        {"exists": {"field": "url.query"}},
                    ],
                }},
                "sort": [{"event.start": "asc"}, {"_shard_doc": "asc"}],
                "_source": ["event.start", "http.request.method",
                            "http.request.sparql", "url.query",
                            "http.response.status_code"],
            }
            if search_after is not None:
                body["search_after"] = search_after
            resp = es_json(es_url, "POST", "/_search", body=body)
            hits = resp["hits"]["hits"]
            if not hits:
                break
            for hit in hits:
                src = hit["_source"]
                sparql = extract_sparql(src)
                records.append({
                    "_id": hit["_id"],
                    "event_start": src.get("event", {}).get("start"),
                    "method": src.get("http", {}).get("request", {}).get("method"),
                    "sparql": sparql,
                    "captured_status": captured_status(src),
                })
            search_after = hits[-1]["sort"]
    finally:
        try:
            es_json(es_url, "DELETE", "/_pit", body={"id": pit_id})
        except Exception:
            pass
    return records


class KeptConnection:
    """A connection to the store that stays open between the reads of one
    process, the way a proxy with a connection pool keeps its connections.

    The server may close the connection while it is idle. That shows before a
    request is sent, or when a request on a connection that was used before
    ends before the headers of an answer are in; the request is then sent once
    more on a new connection. A request that fails in any other way is not sent
    again. Use it for reads only: a write must never be sent twice.

    It connects straight to the store; the proxy settings of the environment
    (http_proxy and the like) are not used."""

    def __init__(self, target, timeout):
        parts = urllib.parse.urlsplit(target)
        self.key = (target, timeout)
        host = parts.hostname or ""
        if ":" in host:
            # an IPv6 address: in brackets, or http.client takes what follows
            # its last colon for the port
            host = f"[{host}]"
        if parts.scheme == "https":
            # one TLS context for every connection, made here, before the clock
            # of a request runs, and set up as http.client sets up its own
            context = ssl.create_default_context()
            context.set_alpn_protocols(["http/1.1"])
            if context.post_handshake_auth is not None:
                context.post_handshake_auth = True
            self.open = lambda: http.client.HTTPSConnection(host, parts.port, timeout=timeout,
                                                            context=context)
        else:
            self.open = lambda: http.client.HTTPConnection(host, parts.port, timeout=timeout)
        self.path = (parts.path or "/") + (f"?{parts.query}" if parts.query else "")
        self.connection = None
        self.opened = 0  # connections opened so far
        self.resent = 0  # requests sent a second time, on a new connection

    def close(self):
        if self.connection is not None:
            self.connection.close()
            self.connection = None

    def idle(self):
        """True when the connection is open and the server has sent nothing
        since the last answer: no end of the connection, no message that
        nobody asked for."""
        if self.connection is None or self.connection.sock is None:
            return False
        readable, _, _ = select.select([self.connection.sock], [], [], 0)
        return not readable

    def post(self, data, headers):
        """Send a form POST and read the whole answer; returns (status,
        headers, body)."""
        while True:
            reused = self.idle()
            try:
                if not reused:
                    self.close()
                    connection = self.open()
                    connection.connect()
                    self.connection = connection
                    self.opened += 1
                self.connection.request("POST", self.path, body=data, headers=headers)
                response = self.connection.getresponse()
            except ConnectionError:
                # the connection ended before the headers of an answer were in
                self.close()
                if reused:
                    self.resent += 1
                    continue  # the server closed it while it was idle
                raise
            except BaseException:
                self.close()
                raise
            try:
                body = response.read()
            except Exception:
                self.close()
                if 200 <= response.status < 300:
                    raise
                # an error answer whose body did not come in whole keeps its
                # status, as on a new connection
                body = b""
            except BaseException:
                self.close()
                raise
            if response.will_close:
                self.close()
            return response.status, response.headers, body


# Headers a --header may not give: the ones the replay sets itself, and the
# ones that decide how a request is framed or an answer encoded, which the
# replay leaves to http.client and urllib. Given anyway, they are either not
# sent as recorded (urllib replaces Connection) or break the request or the
# answer (an unframed body, a gzipped answer the replay cannot read).
OWN_HEADERS = {"content-type", "content-length", "accept", "host",
               "connection", "keep-alive", "transfer-encoding", "te", "upgrade",
               "accept-encoding", "content-encoding"}
# A header whose name holds one of these words carries a credential: the
# results file and the report name it without its value. The mu-auth-* headers
# of sparql-parser and mu-authorization (mu-auth-sudo, mu-auth-allowed-groups)
# say how a request was scoped and are recorded in full.
SECRET_WORDS = ("auth", "cookie", "token", "secret", "password", "passwd", "session", "credential", "key",
                "signature")
HEADER_NAME = re.compile(r"[!#$%&'*+.^_`|~0-9A-Za-z-]+\Z")
# In a header value: every control character but the tab. http.client only
# refuses a line end, and a store may close the connection on another one.
CONTROL = re.compile(r"[\x00-\x08\x0a-\x1f\x7f]")


def is_secret(name):
    """Whether the value of the header ``name`` stays out of the results file and the report."""
    name = name.lower()
    return not name.startswith("mu-auth-") and any(word in name for word in SECRET_WORDS)


def check_header_value(option, value):
    """Raises ValueError, naming ``option`` and never the value, when the value cannot be sent as a header."""
    if "\r" in value or "\n" in value:
        raise ValueError(f"{option}: a value cannot span lines")
    if CONTROL.search(value):
        raise ValueError(f"{option}: a value cannot hold control characters")
    try:
        value.encode("latin-1")  # what http.client sends header values as
    except UnicodeEncodeError:
        raise ValueError(f"{option}: HTTP sends a header value as Latin-1 text, "
                         f"and this value has other characters") from None


def parse_headers(values, access_token=None):
    """The --header values ('NAME: VALUE') as (name, value) pairs, in the order
    given. Raises ValueError, saying why, for one that cannot be sent, and for
    an --access-token that cannot be: its text is never part of the message."""
    if access_token:
        check_header_value("--access-token", access_token)
    pairs, seen = [], set()
    for number, text in enumerate(values, 1):
        name, colon, value = text.partition(":")
        name, value = name.strip(), value.strip()
        if not colon or not HEADER_NAME.match(name):
            # named by its place only: the text may be or hold a credential
            raise ValueError(f"--header number {number}: give it as 'NAME: VALUE'")
        check_header_value(f"--header {name}", value)
        if name.lower() in OWN_HEADERS:
            raise ValueError(f"--header {name}: the replay controls that header itself")
        if name.lower() == "authorization" and access_token:
            raise ValueError("--header Authorization: --access-token sets that header already; give one of the two")
        if name.lower() in seen:
            raise ValueError(f"--header {name}: given more than once")
        seen.add(name.lower())
        pairs.append((name, value))
    return tuple(pairs)


def recorded_headers(pairs, access_token=None):
    """The headers as the results file and the report show them: the
    Authorization header of --access-token first, if any, then the --header
    pairs, a credential without its value."""
    if access_token:
        pairs = (("Authorization", f"Bearer {access_token}"),) + tuple(pairs)
    return [f"{name}: {'(not recorded)' if is_secret(name) else value}" for name, value in pairs]


# The headers in which Virtuoso names the row limit of an answer, and the key
# of each in a record (see answers.at_row_limit).
ROW_LIMIT_HEADERS = (("X-SPARQL-MaxRows", "max_rows"),
                     ("X-SPARQL-MaxRows-Limit", "max_rows_limit"))


def row_limits(headers):
    """What the headers of an answer say about the row limit it ran with, as
    the keys of a record; {} when they say nothing."""
    found = {}
    for name, key in ROW_LIMIT_HEADERS:
        value = (headers.get(name) or "").strip()
        if value.isascii() and value.isdigit() and len(value) <= 18 and int(value) > 0:
            found[key] = int(value)
    return found


def replay_query(target, sparql, kind, timeout, access_token=None, form=None, connection=None,
                 extra_headers=(), parameter=None):
    """Send one request. Returns (duration, status, error, content_type, body,
    limits); the body is only kept for successful responses and is read inside
    the timing. ``limits`` is what a successful response says about its row
    limit (see row_limits).

    A read goes over ``connection`` (a KeptConnection) when one is given, and
    otherwise over a new connection. An update, and a request of an unknown
    kind that may be one, always gets a new connection: a KeptConnection may
    send a request twice, and a write must not be applied twice.
    ``extra_headers`` are (name, value) pairs from parse_headers, sent as well.
    ``parameter`` names a request parameter to send next to the text, with the
    value true (see scope.union_parameter)."""
    if kind == "update":
        params = {"update": sparql}
        accept = "*/*"
    else:
        params = {"query": sparql}
        accept = (GRAPH_ACCEPT if form in ("construct", "describe")
                  else "application/sparql-results+json")
    if parameter:
        params[parameter] = "true"
    data = urllib.parse.urlencode(params).encode()
    headers = {"Content-Type": "application/x-www-form-urlencoded", "Accept": accept}
    if access_token:
        headers["Authorization"] = f"Bearer {access_token}"
    headers.update(extra_headers)
    req = urllib.request.Request(target, data=data, method="POST", headers=headers)
    content_type, body, limits = None, b"", {}
    start = time.perf_counter()
    try:
        if connection is not None and kind == "select":
            status, answered, body = connection.post(data, headers)
            content_type, error = answered.get("Content-Type"), None
            if 200 <= status < 300:
                limits = row_limits(answered)
            else:
                error, body = summarize(body.decode("utf-8", "replace"), 2000), b""
                if 300 <= status < 400:
                    error = not_followed(answered.get("Location"))
        else:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                body = resp.read()
                status, error = resp.status, None
                content_type = resp.headers.get("Content-Type")
                limits = row_limits(resp.headers)
    except urllib.error.HTTPError as exc:
        try:
            detail = exc.read().decode("utf-8", "replace")
        except Exception:
            detail = ""
        finally:
            exc.close()
        status, error = exc.code, summarize(detail, 2000)
        if 300 <= exc.code < 400:
            error = not_followed(exc.headers.get("Location"))
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        status, error = None, str(exc)
    except http.client.HTTPException as exc:
        # the connection closed before the response was complete: a failed
        # request, not a short answer
        status, error, body, limits = None, f"incomplete response: {exc!r}"[:300], b"", {}
    duration = time.perf_counter() - start
    return duration, status, error, content_type, body, limits


class NoRedirect(urllib.request.HTTPRedirectHandler):
    """Leaves a redirect unfollowed, so that it counts as a failed request.
    urllib would send the request again as a GET without its body to the
    address the answer names, with every header, the credentials included,
    and the replay would record that answer as the one to the request."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def not_followed(location):
    """The error text of a request that was answered with a redirect."""
    if not location:
        return "a redirect without a Location, not followed"
    return f"a redirect to {summarize(location, 300)}, not followed: give the final address as the target"


def warm_up(target):
    """Do once per process, before the clock of a request runs, what its first
    request would otherwise pay for: urllib's opener (it loads the CA
    certificates for HTTPS, also for an http target), the codec and the
    lookup of the host name, and the parser of response headers."""
    urllib.request.install_opener(urllib.request.build_opener(NoRedirect))
    parts = urllib.parse.urlsplit(target)
    try:
        socket.getaddrinfo(parts.hostname, parts.port or (443 if parts.scheme == "https" else 80),
                           type=socket.SOCK_STREAM)
    except (OSError, UnicodeError, ValueError):
        pass  # the request itself reports what is wrong with the target
    http.client.parse_headers(io.BytesIO(b"Content-Type: text/plain\r\n\r\n"))


# What replaying one request needs to know, the same for every request of a run.
Settings = collections.namedtuple(
    "Settings", "target timeout access_token pad_scope pad_graphs "
                "scope_encoding answer_check max_answer_bytes keep_alive headers "
                "union_default_graph",
    defaults=((), False))

_kept_connection = None  # of this process, with --keep-alive


def kept_connection(settings):
    """The connection this process keeps open to the store; None without --keep-alive."""
    global _kept_connection
    if not settings.keep_alive:
        return None
    if _kept_connection is None or _kept_connection.key != (settings.target, settings.timeout):
        if _kept_connection is not None:
            _kept_connection.close()
        _kept_connection = KeptConnection(settings.target, settings.timeout)
    return _kept_connection


def close_kept_connection():
    global _kept_connection
    if _kept_connection is not None:
        _kept_connection.close()
        _kept_connection = None


def replay_one(seq, query, settings):
    """Replay request number ``seq`` of the list.

    Returns (record, seconds spent on the answer signature, seconds spent on
    padding and rewriting the scope and on deciding whether the request reads
    all graphs). Neither is part of the request's duration: the request is
    written before the clock starts and the answer is parsed after it has
    stopped."""
    kind = classify(query["sparql"])
    form = first_keyword(query["sparql"]) if kind == "select" else None
    sent, scope_note, padded, pad_note = query["sparql"], None, False, None
    parameter = union_note = None
    rewrite_start = time.perf_counter()
    if settings.union_default_graph:
        # decided on the captured text: a read that is rewritten below had a
        # FROM list, and its new text names a graph for every pattern
        parameter, union_note = scope.union_parameter(sent, update=kind == "update")
    if kind == "select" and settings.pad_scope > 0:
        longer, pad_note = scope.pad_scope(sent, settings.pad_scope,
                                           settings.pad_graphs)
        if longer is not None:
            sent, padded = longer, True
    if kind == "select" and settings.scope_encoding != "from":
        rewritten, scope_note = scope.rewrite_scope(sent,
                                                    settings.scope_encoding)
        sent = rewritten or sent
    rewrite_time = time.perf_counter() - rewrite_start
    connection = kept_connection(settings)
    opened, resent = (connection.opened, connection.resent) if connection else (0, 0)
    replayed_at = iso_millis(datetime.now(timezone.utc))
    duration, status, error, content_type, body, limits = replay_query(
        settings.target, sent, kind, settings.timeout,
        access_token=settings.access_token, form=form, connection=connection,
        extra_headers=settings.headers, parameter=parameter)
    answer, check_time = {}, 0.0
    if kind != "update" and settings.answer_check:
        check_start = time.perf_counter()
        answer = answers.answer_signature(form, status, content_type, body,
                                          max_bytes=settings.max_answer_bytes)
        check_time = time.perf_counter() - check_start
    body = None  # do not hold a large answer until the next request
    record = {
        "seq": seq,
        "replayed_at": replayed_at,
        "_id": query["_id"],
        "event_start": query["event_start"],
        "original_method": query["method"],
        "captured_status": query.get("captured_status"),
        "kind": kind,
        "form": form,
        "duration": duration,
        "status": status,
        "error": error,
        "error_class": answers.error_class(status, error,
                                           answer.get("body_error")),
        "sparql": query["sparql"],
    }
    record.update(answer)
    record.update(limits)  # max_rows, max_rows_limit: the row limit the store named
    if parameter:
        record["union"] = True  # sent with the parameter that reads all graphs
    elif union_note:
        record["union_note"] = union_note  # may need that parameter, and went out without it
    if scope_note:
        record["scope"] = scope_note  # "sparql" stays the captured text
    if padded:
        record["padded"] = True
    elif pad_note not in (None, "no FROM list"):
        record["pad_note"] = pad_note  # has a FROM list and was sent as it is
    if connection and connection.opened > opened:
        # with --keep-alive: this request had to open a connection, so its
        # duration includes that
        record["opened_connection"] = True
    if connection and connection.resent > resent:
        # the kept connection ended before an answer came in, and the read went
        # out once more on a new one; its duration covers both attempts
        record["sent_twice"] = True
    return record, check_time, rewrite_time


_worker_settings = None  # set once in every worker process


def _worker_start(settings):
    global _worker_settings
    _worker_settings = settings
    # Ctrl-C reaches every process of the group; the parent stops the workers
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    threading.Thread(target=_leave_with_parent, daemon=True).start()
    warm_up(settings.target)


def _leave_with_parent():
    """End this worker when the parent process is gone. A parent that is
    killed cannot stop its workers, and they would wait for a next request
    forever."""
    parent = multiprocessing.parent_process()
    if parent is not None:
        multiprocessing.connection.wait([parent.sentinel])
        os._exit(1)


def _worker_ready(seconds):
    time.sleep(seconds)  # long enough for every other worker to start as well


def _worker_replay(seq, query):
    record, check_time, rewrite_time = replay_one(seq, query, _worker_settings)
    record["sparql"] = None  # the parent has the text; do not send it back
    return record, check_time, rewrite_time


def start_workers(settings, count):
    """A pool of ``count`` processes that each replay one request at a time.

    Processes and not threads: only one thread of a Python process runs at a
    time, so a thread that builds a request or parses an answer holds up the
    clock of the others. A store that answers within a millisecond would then
    be measured slower than it is."""
    pool = concurrent.futures.ProcessPoolExecutor(
        count, mp_context=multiprocessing.get_context("spawn"),
        initializer=_worker_start, initargs=(settings,))
    # start every worker before the clock of the replay runs
    list(pool.map(_worker_ready, [0.3] * count))
    return pool


class Stop:
    """What SIGINT and SIGTERM do while the requests are replayed: the replay
    stops and keeps what was answered.

    An exception that a signal handler raises arrives between any two steps of
    the main thread. In the middle of pool.submit() it can leave a lock of the
    pool held, and the process then never ends; between taking an answer and
    writing it, the answer is lost; and on the backward jump of a loop whose
    body ends in an ``if``, Python 3.14 runs neither the except nor the finally
    clause around that loop (python/cpython issue 130279, seen with 3.14.4),
    so that nothing of what waited is written. So this handler only raises
    while a sequential replay is inside a request, which the signal has to
    end: the exception then comes out of a call. Everywhere else it notes the
    signal, and the replay stops at its next step (``check``).

    timeout(1) sends its signal to the replay and then once more to the
    replay's process group, and a second Ctrl-C does the same: after the first
    signal another one changes nothing. Only when the replay has still not
    begun to stop ``GRACE`` seconds later does a signal end it there and then:
    the main thread is then held up somewhere that does not look."""

    GRACE = 2.0

    def __init__(self):
        self.signum = None  # the signal that asked to stop
        self.at = None  # when it came, on the monotonic clock
        self.in_request = False  # a sequential replay is inside a request
        self.wake = None  # with workers: wakes the loop that waits for an answer
        self.noticed = False  # the replay has begun to stop

    def __call__(self, signum, frame):
        if self.signum is None:
            self.signum, self.at = signum, time.monotonic()
            if self.wake is not None:
                self.wake()
            if self.in_request:
                raise self.stopping()
        elif not self.noticed and time.monotonic() - self.at >= self.GRACE:
            raise self.stopping()

    def exception(self):
        """What ends the replay: KeyboardInterrupt, as Ctrl-C always did, or the
        exit status that a shell gives a program which SIGTERM ended."""
        if self.signum == signal.SIGINT:
            return KeyboardInterrupt()
        return SystemExit(128 + self.signum)

    def stopping(self):
        """The replay begins to stop here. What follows keeps the answers that
        came in, and no later signal may cut that short."""
        self.noticed = True
        return self.exception()

    def check(self):
        """Stop here when a signal has asked for it."""
        if self.signum is not None:
            raise self.stopping()


def stop_workers(pool):
    """Stop the pool without waiting for requests that are still in flight."""
    processes = list((getattr(pool, "_processes", None) or {}).values())
    pool.shutdown(wait=False, cancel_futures=True)
    for process in processes:
        process.terminate()


def replay_all(queries, settings, pool=None, workers=1, held=None, stop=None):
    """Replay the list; yields (record, check time, rewrite time) per request,
    in list order.

    Without a pool the requests are sent one after the other. With a pool, up
    to ``workers`` reads are in flight at a time. Requests are handed out in
    list order, and a request that is not a read runs alone: it waits until
    every request before it has been answered, and nothing else starts until
    it is done. Every read therefore sees the data it sees in a sequential
    replay.

    ``held`` (a dict) receives, by number in the list, the answers that came in
    while a request before them was still in flight and that have not been
    yielded yet. When the replay is stopped, they are still in it.

    ``stop`` (a Stop) tells when a signal has asked the replay to end. It then
    raises what Stop.exception gives instead of sending a next request. With a
    pool that never happens between an answer and the yield that hands it on;
    without one, the signal ends the request that is in flight."""
    stop = stop or Stop()
    if pool is None:
        for seq, query in enumerate(queries, 1):
            # A signal ends the request that is being replayed. Between two
            # requests it is only noted, so that a request that was answered
            # is always handed on.
            stop.in_request = True
            try:
                stop.check()
                answer = replay_one(seq, query, settings)
            finally:
                stop.in_request = False
            yield answer
        return
    # Reads are handed to the pool ahead of the workers, so that a worker
    # finds its next request waiting and does not stand still until this
    # process has seen its last answer. Only ``workers`` of them are in flight.
    ahead = workers
    answered = queue.SimpleQueue()
    handed_out = {}
    finished = held if held is not None else {}
    next_seq = 1
    # A signal wakes the wait for an answer. SimpleQueue.put may be called from a
    # signal handler: it is reentrant.
    stop.wake = lambda: answered.put(None)

    def collect():
        future = answered.get()
        if future is None:
            stop.check()  # woken by a signal
            return
        finished[handed_out.pop(future)] = future.result()

    def in_order():
        nonlocal next_seq
        while next_seq in finished:
            stop.check()  # what is left stays in ``finished``, for the caller to keep
            record, check_time, rewrite_time = finished.pop(next_seq)
            record["sparql"] = queries[next_seq - 1]["sparql"]
            next_seq += 1
            yield record, check_time, rewrite_time

    try:
        for seq, query in enumerate(queries, 1):
            alone = classify(query["sparql"]) != "select"
            while handed_out and (alone or len(handed_out) >= workers + ahead):
                collect()
                yield from in_order()
            stop.check()
            future = pool.submit(_worker_replay, seq, query)
            handed_out[future] = seq
            future.add_done_callback(answered.put)
            if alone:
                collect()
                yield from in_order()
        while handed_out:
            collect()
            yield from in_order()
    except BaseException:
        # stopped: keep the answers that have come in but were not collected
        for future, seq in handed_out.items():
            if future.done() and not future.cancelled() and future.exception() is None:
                finished[seq] = future.result()
        raise
    finally:
        stop.wake = None


def result_line(record):
    """The line of the results file for a record."""
    out = dict(record)
    out["duration_ms"] = round(out.pop("duration") * 1000, 3)
    return json.dumps(out) + "\n"


def request_list_id(queries):
    """Short id of a request list: equal for two lists exactly when they hold
    the same requests, with the same ids, in the same order."""
    digest = hashlib.sha256()
    for query in queries:
        digest.update(repr((query["_id"], query["sparql"])).encode("utf-8", "backslashreplace"))
    return digest.hexdigest()[:16]


def load_queries_file(path):
    """Read requests from a JSONL file: a previous --results-file, or lines with
    the key sparql and, optionally, _id, event_start and method."""
    records = []
    seen = {}
    with open(path, encoding="utf-8") as handle:
        for number, line in enumerate(handle, 1):
            line = line.strip()
            if not line:
                continue
            try:
                item = json.loads(line)
            except ValueError as exc:
                sys.exit(f"{path}: line {number} is not JSON: {exc}")
            if isinstance(item, dict) and "_meta" in item:
                continue  # header line of an export or results file
            sparql = item.get("sparql") if isinstance(item, dict) else None
            if not isinstance(sparql, str) or not sparql.strip():
                sys.exit(f"{path}: line {number} has no 'sparql' text")
            key = item.get("_id") or f"line-{number}"
            if key in seen:
                sys.exit(f"{path}: _id {key!r} occurs on lines {seen[key]} and "
                         f"{number}; ids must be unique to compare two replays")
            seen[key] = number
            records.append({
                "_id": key,
                "event_start": item.get("event_start"),
                "method": item.get("method") or item.get("original_method"),
                "sparql": sparql,
                "captured_status": captured_status(
                    {"http": {"response": {"status_code": item.get("captured_status")}}}),
            })
    return records


def find_default_index(es_url):
    result = es_json(es_url, "GET", "/_cat/indices",
                     params={"format": "json", "h": "index,creation.date"})
    indices = [(entry.get("creation.date") or "", entry["index"])
               for entry in result
               if entry.get("index", "").startswith("http-log-")]
    if not indices:
        sys.exit(f"No index with prefix 'http-log-' found in {es_url}")
    # Most recent index: by creation date if reported, else lexicographically
    # last (index names typically end with a timestamp/date).
    return sorted(indices, key=lambda x: (x[0], x[1]))[-1][1]


def parse_timestamp(value, now, option):
    """The moment that --from or --until names: absolute (read as UTC when it
    has no offset), or relative and then counted back from ``now``."""
    m = RELATIVE_FROM_RE.match(value)
    if m:
        return now - timedelta(seconds=int(m.group(1))
                               * RELATIVE_FROM_UNITS[m.group(2).lower()])
    try:
        parsed = datetime.fromisoformat(value)
    except ValueError:
        sys.exit(f"Invalid {option} timestamp {value!r}: expected an ISO "
                 "8601 timestamp (e.g. 2026-09-29T11:55:01, read as UTC "
                 "unless it has an offset such as +02:00) or a relative "
                 "offset back (e.g. 1h, 30m, 2d)")
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed


def iso_millis(dt):
    return dt.astimezone(timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%S.%f")[:-3] + "Z"


def summarize(text, limit=200):
    text = " ".join(text.split())
    return text[:limit]


def fmt_duration(seconds):
    return f"{seconds * 1000:.1f} ms"


def print_kind_report(name, records, preview_length, overlapping=False):
    """``overlapping``: the requests were in flight at the same time, so their
    durations add up to more than the time the replay took."""
    print(f"\n{name} queries: {len(records)}")
    if not records:
        print("  (none)")
        return
    durations = [r["duration"] for r in records]
    errors = [r for r in records if r["error_class"]]
    succeeded = sorted(r["duration"] for r in records if not r["error_class"])
    print(f"  total duration : {fmt_duration(sum(durations))}"
          + (" (added up over requests that overlap)" if overlapping else ""))
    print(f"  succeeded      : {len(succeeded)} in "
          f"{fmt_duration(sum(succeeded))}")
    if errors:
        kinds = collections.Counter(r["error_class"] for r in errors)
        print(f"  failed         : {len(errors)} in "
              f"{fmt_duration(sum(r['duration'] for r in errors))} ("
              + ", ".join(f"{k}={v}" for k, v in sorted(kinds.items())) + ")")
    else:
        print("  failed         : 0")
    if succeeded:
        # Durations of the requests that succeeded only: a fast rejection or a
        # long timeout says nothing about how long the store needs to answer.
        median, p95, p99 = (answers.percentile(succeeded, fraction)
                            for fraction in (0.5, 0.95, 0.99))
        print("  of the succeeded requests:")
        print(f"    min duration : {fmt_duration(succeeded[0])}")
        print(f"    median       : {fmt_duration(median)}")
        print(f"    avg duration : "
              f"{fmt_duration(sum(succeeded) / len(succeeded))}")
        print(f"    p95          : {fmt_duration(p95)}")
        print(f"    p99          : {fmt_duration(p99)}")
        print(f"    max duration : {fmt_duration(succeeded[-1])}")
    checked = [r for r in records if r.get("answer")]
    if checked:
        empty = sum(1 for r in checked
                    if r["answer"] != "boolean" and r.get("rows") == 0)
        print(f"  answers checked: {len(checked)} ({empty} without rows)")
    limited = collections.Counter(answers.at_row_limit(r) for r in records
                                  if not r["error_class"])
    del limited[None]
    if limited:
        # the store named its row limit with these answers, and they have that
        # many rows: it may have cut them short, and answered HTTP 200
        print(f"  at a row limit : {sum(limited.values())} may be cut short ("
              + ", ".join(f"{count} at the store's limit of {limit} rows"
                          for limit, count in sorted(limited.items())) + ")")
    print("  10 longest requests:")
    top = heapq.nlargest(10, records, key=lambda r: r["duration"])
    for i, r in enumerate(top, 1):
        status = str(r["status"]) if r["status"] is not None else "ERR"
        marker = "" if not r["error_class"] else " [ERROR]"
        preview = summarize(r["sparql"], preview_length)
        print(f"    {i:2}. {fmt_duration(r['duration']):>12}  "
              f"{r['event_start']}  [{status}]{marker}  {r['_id']}  {preview}")
    for r in errors[:5]:
        detail = r["error"] or r.get("body_error") or ""
        print(f"    error detail: [{r['status']}] "
              f"{summarize(detail, preview_length)}")
        print(f"                 _id: {r['_id']}  "
              f"query: {summarize(r['sparql'], preview_length)}")


def timeline(records, blocks):
    """Summaries of consecutive blocks of requests, to see how durations move
    during a replay, for example after a phase with many updates."""
    if blocks <= 0 or not records:
        return []
    size = -(-len(records) // blocks)
    rows = []
    for start in range(0, len(records), size):
        block = records[start:start + size]
        reads = sorted(r["duration"] for r in block
                       if r["kind"] != "update" and not r["error_class"])
        rows.append({
            "first": block[0]["seq"], "last": block[-1]["seq"],
            "started": block[0].get("replayed_at"),
            "reads": sum(1 for r in block if r["kind"] != "update"),
            "updates": sum(1 for r in block if r["kind"] == "update"),
            "failed": sum(1 for r in block if r["error_class"]),
            "read_median": answers.percentile(reads, 0.5) if reads else None,
            "read_p95": answers.percentile(reads, 0.95) if reads else None,
            "duration": sum(r["duration"] for r in block),
        })
    return rows


def print_timeline(records, blocks, overlapping=False):
    rows = timeline(records, blocks)
    if len(rows) < 2:
        return
    print(f"\nTimeline: {len(rows)} blocks of consecutive requests "
          f"(read durations: reads that succeeded"
          + ("; block time: the durations added up, of requests that overlap"
             if overlapping else "") + ")")
    print(f"  {'requests':>15} {'started (UTC)':>14} {'reads':>7} "
          f"{'updates':>8} {'failed':>7} {'read median':>12} "
          f"{'read p95':>11} {'block time':>11}")
    for row in rows:
        span = f"{row['first']}-{row['last']}"
        started = (row["started"] or "")[11:19]
        median = "-" if row["read_median"] is None else fmt_duration(row["read_median"])
        p95 = "-" if row["read_p95"] is None else fmt_duration(row["read_p95"])
        print(f"  {span:>15} {started:>14} {row['reads']:>7} "
              f"{row['updates']:>8} {row['failed']:>7} {median:>12} "
              f"{p95:>11} {row['duration']:>9.1f} s")


def parse_args():
    parser = argparse.ArgumentParser(
        description="Replay SPARQL queries from an Elasticsearch http-log "
                    "index against a SPARQL endpoint, one at a time or "
                    "with --concurrency several at a time, with timing "
                    "statistics per query kind.")
    parser.add_argument("--es", default="http://elasticsearch:9200",
                        help="Elasticsearch base URL "
                             "(default: http://elasticsearch:9200)")
    parser.add_argument("--index", default=None,
                        help="Elasticsearch index to read (default: with "
                             "--from, every index with prefix 'http-log-', "
                             "since the capture writes one per day; without "
                             "--from, the most recent of them)")
    parser.add_argument("--service", default="virtuoso",
                        help="Value of fields.compose_service to select "
                             "(default: virtuoso)")
    parser.add_argument("--from", dest="from_timestamp", default=None,
                        metavar="TIMESTAMP",
                        help="Only replay requests with event.start >= "
                             "TIMESTAMP: an ISO 8601 timestamp (e.g. "
                             "2026-09-29T11:55:01, read as UTC unless it "
                             "has an offset such as +02:00) or a relative "
                             "offset back from now (e.g. 1h, 30m, 2d) "
                             "(default: none, but without --from only the "
                             "most recent index is read; see --index)")
    parser.add_argument("--target", default="http://virtuoso:8890/sparql",
                        help="SPARQL endpoint to replay against "
                             "(default: http://virtuoso:8890/sparql)")
    parser.add_argument("--access-token", default=None,
                        help="Access token to send as a Bearer token in the "
                             "Authorization header with every query sent "
                             "to the SPARQL endpoint (e.g. required by "
                             "QLever)")
    parser.add_argument("--header", action="append", default=[],
                        metavar="'NAME: VALUE'",
                        help="Send this HTTP header with every request; "
                             "repeat the option for more headers. With "
                             "'mu-auth-sudo: true', sparql-parser and "
                             "mu-authorization apply no access rules: a SELECT "
                             "or ASK reaches the store with the same meaning, "
                             "but an update becomes the service's own "
                             "requests and delta messages (see the README, "
                             "also for CONSTRUCT and DESCRIBE). The results "
                             "file records the headers, without the value of "
                             "one whose name suggests a credential "
                             "(Authorization, Cookie, a name with token or "
                             "key in it, ...)")
    parser.add_argument("--page-size", type=int, default=1000,
                        help="Elasticsearch page size while fetching "
                             "(default: 1000)")
    parser.add_argument("--limit", type=int, default=None,
                        help="Replay only the first N queries (testing)")
    parser.add_argument("--timeout", type=float, default=300,
                        help="Per-request timeout in seconds (default: 300)")
    parser.add_argument("--progress-every", type=int, default=1000,
                        help="Print a progress line every N replayed queries "
                             "(default: 1000)")
    parser.add_argument("--query-preview-length", type=int, default=350,
                        help="Number of characters to show when printing a "
                             "query or error detail, for both the longest "
                             "requests and the errors "
                             "(default: 350)")
    parser.add_argument("--results-file", default=None,
                        help="Optional JSONL file to write per-query timing "
                             "and answer records as the replay goes; compare "
                             "two of them with compare_results.py")
    parser.add_argument("--queries-file", default=None,
                        help="Read the requests from this JSONL file instead "
                             "of Elasticsearch: the --results-file of an "
                             "earlier run, or lines with the key 'sparql' "
                             "(optionally '_id', 'event_start', 'method'). "
                             "Use it to replay the same list on every store")
    parser.add_argument("--no-answer-check", action="store_true",
                        help="Do not parse the answers into signatures "
                             "(only timings and HTTP status are recorded)")
    parser.add_argument("--max-answer-mb", type=float, default=128,
                        help="Do not parse answers larger than this many "
                             "megabytes; they are recorded as not checked "
                             "(default: 128, 0 = no limit)")
    parser.add_argument("--until", default=None, metavar="TIMESTAMP",
                        help="Only replay requests with event.start <= "
                             "TIMESTAMP, in the same notations as --from "
                             "(default: now). With --until, a relative "
                             "--from counts back from that moment. Give "
                             "both as absolute timestamps to fetch the "
                             "same list again later")
    parser.add_argument("--before", default=None, metavar="TIMESTAMP",
                        help="Only replay requests with event.start < "
                             "TIMESTAMP, in the same notations as --until, "
                             "and in its place. A window from --from to "
                             "--before shares no request with the window "
                             "that starts where it ends")
    parser.add_argument("--export-queries", default=None, metavar="FILE",
                        help="Write the selected requests to this JSONL "
                             "file and stop, without replaying anything. "
                             "Replay the file with --queries-file, so that "
                             "every store gets exactly the same list")
    parser.add_argument("--label", default=None,
                        help="Name of the store and version under test, "
                             "for example 'qlever 0.7.0'; kept in the "
                             "results file and shown by compare_results.py")
    parser.add_argument("--scope-encoding", default="from",
                        choices=("from",) + scope.ENCODINGS,
                        help="How the graph scope of reads with a FROM list "
                             "is written when they are sent: 'from' leaves "
                             "them as captured (default); 'filter' and "
                             "'union' rewrite them (see scope.py). Queries "
                             "the rewriter does not handle are sent as "
                             "captured (padded, with --pad-scope). Compare "
                             "the results with those of an unchanged replay "
                             "on the same store")
    parser.add_argument("--reads-only", action="store_true",
                        help="Replay the reads only: updates, and requests "
                             "that are not recognised as a read, are left "
                             "out of the list. For example to time the same "
                             "reads before and after a run that writes")
    parser.add_argument("--skip-refused-updates", action="store_true",
                        help="Leave out the updates that the store they "
                             "were captured on did not accept (the capture "
                             "recorded another HTTP status than 2xx): they "
                             "changed nothing there. An update without a "
                             "recorded status is kept")
    parser.add_argument("--timeline-blocks", type=int, default=20,
                        help="Number of consecutive blocks of requests in "
                             "the timeline at the end of the report "
                             "(default: 20, 0 = no timeline)")
    parser.add_argument("--pad-scope", type=int, default=0, metavar="N",
                        help="Add N graphs that do not exist to the FROM "
                             "list of every read that has one. The answers "
                             "stay the same; compared with an unpadded "
                             "replay, the durations show what a longer "
                             "scope costs on this store (default: 0)")
    parser.add_argument("--pad-graphs", default=None, metavar="FILE",
                        help="With --pad-scope N: take the N graphs from "
                             "FILE (one IRI per line, no header line) "
                             "instead of names that "
                             "do not exist. They must name no graph that "
                             "holds data. Use IRIs that occur in the data "
                             "for a store that treats an IRI it has never "
                             "seen differently (QLever, with "
                             "--scope-encoding filter)")
    parser.add_argument("--keep-alive", action="store_true",
                        help="Send the reads over a connection that stays "
                             "open, as a proxy with a connection pool does, "
                             "instead of over a new connection per request: "
                             "one connection, or one per worker process "
                             "with --concurrency. Updates, and requests of "
                             "an unknown kind, still get a new connection "
                             "each. The kept connections go straight to the "
                             "store, without the proxy of http_proxy and "
                             "the like. Compare the results with those of a "
                             "replay without it on the same store")
    parser.add_argument("--union-default-graph", action="store_true",
                        help="For Oxigraph, which reads only its default graph "
                             "when a request names no graphs, where Virtuoso "
                             "and QLever read all graphs. Send the parameter "
                             "union-default-graph with every read that has no "
                             "FROM or FROM NAMED, and using-union-graph with "
                             "every update that has a WHERE and no USING or "
                             "WITH. Requests that name their graphs go out as "
                             "they are: with the parameter Oxigraph would "
                             "ignore a FROM list and refuse a USING or WITH. "
                             "Do not start Oxigraph itself with "
                             "--union-default-graph, which does that to every "
                             "request")
    parser.add_argument("--concurrency", type=int, default=1, metavar="N",
                        help="Replay with up to N requests in flight at a "
                             "time, each from its own worker process "
                             "(default: 1, one after the other). Requests "
                             "are handed out in list order; a request that "
                             "is not a read runs alone, so every read sees "
                             "the data it sees in a sequential replay. A "
                             "new request starts when one has been "
                             "answered: this measures how much the store "
                             "answers per second, not how long a user would "
                             "wait at a given rate of requests. Compare the "
                             "results with those of a sequential replay on "
                             "the same store. A worker checks an answer "
                             "before it sends its next request, so large "
                             "answers lower the number in flight; the "
                             "report gives it. --no-answer-check leaves the "
                             "workers and the machine to the requests")
    args, extra = parser.parse_known_args()
    if extra:
        if args.header or args.access_token:
            # not shown: with the quotes of --header 'NAME: VALUE' forgotten,
            # these are the words of its value, which may be a credential
            parser.error(f"{len(extra)} unrecognized argument{'s' if len(extra) > 1 else ''}, not shown as "
                         f"{'they' if len(extra) > 1 else 'it'} may be part of a credential. "
                         f"Quote a header that holds spaces: --header 'NAME: VALUE'")
        parser.error("unrecognized arguments: " + " ".join(extra))
    return args


def main():
    args = parse_args()
    if args.queries_file:
        window = [option for option, value in (("--index", args.index),
                                               ("--from", args.from_timestamp),
                                               ("--until", args.until),
                                               ("--before", args.before)) if value]
        if window:
            sys.exit(f"{', '.join(window)}: not possible with --queries-file. "
                     f"These options select requests in Elasticsearch; a "
                     f"file is replayed as a whole.")
    if args.until and args.before:
        sys.exit("--until and --before both name the end of the window; "
                 "give one of them")
    if args.concurrency < 1:
        sys.exit("--concurrency: give 1 or more requests at a time")
    if args.access_token:
        # as for a --header value, the white space around it is not part of
        # it: "$(cat file)" keeps the carriage return of a Windows line end
        args.access_token = args.access_token.strip()
    try:
        headers = parse_headers(args.header, args.access_token)
    except ValueError as exc:
        sys.exit(str(exc))
    now = datetime.now(timezone.utc)
    cutoff = (parse_timestamp(args.until, now, "--until") if args.until
              else parse_timestamp(args.before, now, "--before") if args.before
              else now)
    cutoff_iso = iso_millis(cutoff)

    pad_graphs = None
    if args.pad_graphs:
        if args.pad_scope <= 0:
            sys.exit("--pad-graphs needs --pad-scope N")
        try:
            pad_graphs = scope.read_padding_graphs(args.pad_graphs)
        except (OSError, ValueError) as exc:
            sys.exit(f"--pad-graphs: {exc}")
        if len(pad_graphs) < args.pad_scope:
            sys.exit(f"--pad-graphs: {args.pad_graphs} lists "
                     f"{len(pad_graphs)} graphs, --pad-scope asks for "
                     f"{args.pad_scope}")

    index = args.index
    if index is None and not args.queries_file:
        if args.from_timestamp:
            # the capture writes one index per day; the window selects
            index = "http-log-*"
            print(f"No --index given; searching {index} for the requests "
                  f"in the window", flush=True)
        else:
            index = find_default_index(args.es)
            print(f"No --index and no --from given; using the most recent "
                  f"index found with prefix 'http-log-': {index}",
                  flush=True)
            if args.until:
                print(f"Warning: requests before the first one in {index} "
                      f"are not read; add --from, or --index 'http-log-*', "
                      f"to search the earlier indices as well.", flush=True)

    from_iso = None
    if args.from_timestamp and not args.queries_file:
        parsed_from = parse_timestamp(args.from_timestamp, cutoff, "--from")
        from_iso = iso_millis(parsed_from)
        if parsed_from > cutoff:
            print(f"Warning: --from {args.from_timestamp} ({from_iso}) is "
                  f"after the cutoff {cutoff_iso}; no requests will "
                  "match.", flush=True)

    if args.queries_file:
        queries = load_queries_file(args.queries_file)
        print(f"Read {len(queries)} requests from {args.queries_file}.",
              flush=True)
    else:
        bounds = f"event.start {'<' if args.before else '<='} {cutoff_iso}"
        if from_iso:
            bounds += f" and event.start >= {from_iso}"
        print(f"Fetching requests to service '{args.service}' from "
              f"{args.es}/{index} with {bounds} ...", flush=True)
        queries = fetch_queries(args.es, index, args.service, cutoff_iso,
                                args.page_size, from_iso=from_iso,
                                before=bool(args.before))
        print(f"Fetched {len(queries)} requests with a SPARQL query.",
              flush=True)

    if args.limit is not None:
        queries = queries[:args.limit]
        print(f"Limiting replay to the first {len(queries)} queries.",
              flush=True)

    if args.reads_only:
        kinds = collections.Counter(classify(q["sparql"]) for q in queries)
        queries = [q for q in queries if classify(q["sparql"]) == "select"]
        print(f"Reads only: left out {kinds['update']} updates and "
              f"{kinds['other']} requests of another kind.", flush=True)

    refused = unknown = None
    if args.skip_refused_updates:
        updates = [q for q in queries if classify(q["sparql"]) == "update"]
        refused = collections.Counter(
            q["captured_status"] for q in updates
            if q.get("captured_status") is not None
            and not 200 <= q["captured_status"] < 300)
        unknown = sum(1 for q in updates if q.get("captured_status") is None)
        left_out = {id(q) for q in updates
                    if q.get("captured_status") in refused}
        queries = [q for q in queries if id(q) not in left_out]
        print(f"Refused updates: left out {sum(refused.values())} of "
              f"{len(updates)} updates, which the store they were captured "
              f"on did not accept"
              + (" (" + ", ".join(f"HTTP {status}: {count}" for status, count
                                  in sorted(refused.items())) + ")"
                 if refused else "")
              + (f"; {unknown} have no recorded status and were kept"
                 if unknown else ""), flush=True)

    if not queries:
        print("Warning: the request list is empty.", flush=True)

    list_id = request_list_id(queries)
    if args.queries_file:
        source = {"queries_file": args.queries_file}
    else:
        source = {"elasticsearch": args.es, "index": index,
                  "service": args.service, "from": from_iso,
                  "before" if args.before else "until": cutoff_iso}
    meta = {"written": iso_millis(datetime.now(timezone.utc)),
            "requests": len(queries), "request_list": list_id,
            "source": source, "reads_only": args.reads_only}
    if args.skip_refused_updates:
        meta["refused_updates_left_out"] = sum(refused.values())
        meta["updates_without_captured_status"] = unknown
    print(f"Request list  : {len(queries)} requests, id {list_id}", flush=True)

    if args.export_queries:
        with open(args.export_queries, "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"_meta": meta}) + "\n")
            for query in queries:
                handle.write(json.dumps(query) + "\n")
        print(f"Wrote the request list to {args.export_queries}; replay it "
              f"with --queries-file.")
        return

    settings = Settings(
        target=args.target, timeout=args.timeout,
        access_token=args.access_token, pad_scope=args.pad_scope,
        pad_graphs=pad_graphs, scope_encoding=args.scope_encoding,
        answer_check=not args.no_answer_check,
        max_answer_bytes=int(args.max_answer_mb * 1024 * 1024),
        keep_alive=args.keep_alive, headers=headers,
        union_default_graph=args.union_default_graph)
    warm_up(args.target)
    # one request to see that the endpoint answers, sent the way the reads
    # will be sent; the replay itself opens its own connections
    _, status, error, _, _, _ = replay_query(args.target,
                                             "SELECT * WHERE {} LIMIT 1",
                                             "select", args.timeout,
                                             access_token=args.access_token,
                                             connection=kept_connection(settings),
                                             extra_headers=headers)
    close_kept_connection()
    if error or status is None or not 200 <= status < 300:
        sys.exit(f"Cannot reach SPARQL endpoint {args.target}: "
                 f"{error or status}")

    results_file = None
    if args.results_file:
        # line-buffered: a replay that is stopped keeps what it has done
        results_file = open(args.results_file, "w", encoding="utf-8",
                            buffering=1)
        results_file.write(json.dumps({"_meta": dict(
            meta, target=args.target, label=args.label,
            answer_check=not args.no_answer_check,
            scope_encoding=args.scope_encoding,
            pad_scope=args.pad_scope, pad_graphs=args.pad_graphs,
            concurrency=args.concurrency,
            keep_alive=args.keep_alive,
            union_default_graph=args.union_default_graph,
            headers=recorded_headers(headers, args.access_token))}) + "\n")

    stats = {"select": [], "update": [], "other": []}
    in_order = []
    kind_counts = {"select": 0, "update": 0, "other": 0}
    error_count = 0
    # Time spent on answer signatures and on padding and rewriting scopes. A
    # sequential replay keeps both out of the wall time. With several requests
    # at a time the workers spend it while other requests are in flight, so it
    # cannot be taken out.
    check_time = rewrite_time = 0.0
    sequential = args.concurrency == 1
    pool = None if sequential else start_workers(settings, args.concurrency)
    replay_start = time.perf_counter()

    def elapsed():
        spent = time.perf_counter() - replay_start
        return spent - check_time - rewrite_time if sequential else spent

    held = {}  # answers that wait for a request before them, with --concurrency
    stop = Stop()
    previous_handlers = {}
    if threading.current_thread() is threading.main_thread():  # only the main thread can set a handler
        # only where the signal ends the replay anyway: not where it is ignored,
        # or where a program that calls main() handles it itself
        for signum, default in ((signal.SIGINT, signal.default_int_handler),
                                (signal.SIGTERM, signal.SIG_DFL)):
            if signal.getsignal(signum) == default:
                previous_handlers[signum] = signal.signal(signum, stop)
    replay = replay_all(queries, settings, pool, args.concurrency, held, stop)
    try:
        for record, check_seconds, rewrite_seconds in replay:
            check_time += check_seconds
            rewrite_time += rewrite_seconds
            kind = record["kind"]
            stats[kind].append(record)
            in_order.append(record)
            kind_counts[kind] += 1
            if record["error_class"]:
                error_count += 1
            if results_file:
                results_file.write(result_line(record))
            if record["seq"] % args.progress_every == 0:
                print(f"[{record['seq']}/{len(queries)}] "
                      f"select={kind_counts['select']} "
                      f"update={kind_counts['update']} "
                      f"other={kind_counts['other']} errors={error_count} "
                      f"elapsed={elapsed():.1f}s "
                      f"last={fmt_duration(record['duration'])}", flush=True)
        wall_time = elapsed()
    except BaseException as stopped:
        # from here on a signal changes nothing: what follows keeps what was answered
        stop.noticed, stop.in_request = True, False
        replay.close()  # it keeps in ``held`` what had come in
        # Answers that came in while a request before them was still in flight
        # have not been written yet. Keep them, in list order, with a gap where
        # a request had no answer yet. This comes first: stopping the workers
        # is what could go wrong.
        if results_file:
            try:
                for seq in sorted(held):
                    record = held[seq][0]
                    record["sparql"] = queries[seq - 1]["sparql"]
                    results_file.write(result_line(record))
            except OSError:
                pass  # the results file itself failed; that error follows
        if pool is not None:
            stop_workers(pool)  # do not wait for what is still in flight
        answered = f"{len(in_order) + len(held)} of {len(queries)} requests had been answered"
        broken = isinstance(stopped, concurrent.futures.process.BrokenProcessPool)
        if stop.signum is not None:
            print(f"Stopped by {signal.Signals(stop.signum).name} after {answered}.", file=sys.stderr, flush=True)
            if broken:
                # the signal reached the workers as well, and ended them
                # before this process got to stop
                raise stop.exception() from None
        elif broken:
            sys.exit(f"A worker process stopped unexpectedly after {answered}; "
                     f"the replay was not completed.")
        raise
    else:
        if pool is not None:
            pool.shutdown()
    finally:
        close_kept_connection()
        if results_file:
            results_file.close()
        for signum, handler in previous_handlers.items():
            signal.signal(signum, handler)

    print(f"\nSPARQL replay report")
    print(f"====================")
    if args.queries_file:
        print(f"Requests from : {args.queries_file}")
    else:
        print(f"Elasticsearch : {args.es}/{index} (service: {args.service})")
        if from_iso:
            print(f"From          : {from_iso}")
        print(f"Cutoff        : {cutoff_iso}")
    print(f"Replay target : {args.target}"
          + (f" ({args.label})" if args.label else ""))
    if headers or args.access_token:
        print(f"Headers sent  : {'; '.join(recorded_headers(headers, args.access_token))}")
    print(f"Request list  : id {list_id}")
    if args.pad_scope > 0:
        padded = sum(1 for r in stats["select"] if r.get("padded"))
        graphs = (f"the first {args.pad_scope} graphs of {args.pad_graphs}"
                  if args.pad_graphs
                  else f"{args.pad_scope} graphs that do not exist")
        unpadded = collections.Counter(r["pad_note"] for r in stats["select"]
                                       if r.get("pad_note"))
        no_from = len(stats["select"]) - padded - sum(unpadded.values())
        print(f"Scope padding : {graphs} added to the FROM list of {padded} "
              f"reads ({no_from} reads have no FROM list)")
        for note, count in unpadded.most_common():
            print(f"                {count} reads were sent as captured: {note}")
    if args.scope_encoding != "from":
        notes = collections.Counter(r["scope"] for r in stats["select"]
                                    if r.get("scope"))
        print(f"Scope encoding: {args.scope_encoding} ("
              + ", ".join(f"{count} {note}" for note, count
                          in notes.most_common()) + ")")
        failed = sum(1 for r in stats["select"]
                     if r.get("scope") == "rewritten" and r["error_class"])
        if failed:
            print(f"                {failed} of the rewritten reads failed; "
                  f"an unchanged replay shows whether the encoding is why")
    if args.union_default_graph:
        with_parameter = collections.Counter(r["kind"] for r in in_order if r.get("union"))
        updates = with_parameter["update"]
        reads = sum(with_parameter.values()) - updates
        print(f"All graphs    : {scope.UNION_READ} sent with "
              f"{reads} request{' that has' if reads == 1 else 's that have'} no FROM, "
              f"{scope.UNION_UPDATE} with {updates} "
              f"update{' that has' if updates == 1 else 's that have'} a WHERE "
              f"and no USING or WITH")
        without = collections.Counter(r["union_note"] for r in in_order if r.get("union_note"))
        for note, count in without.most_common():
            print(f"                {count} request{'' if count == 1 else 's'} went out "
                  f"without it and may read nothing: {note}")
    order = "in file order" if args.queries_file else "ordered by event.start"
    if sequential:
        print(f"Queries       : {len(queries)} replayed sequentially ({order})")
        aside = "not included in the wall time"
    else:
        alone = len(queries) - len(stats["select"])
        print(f"Queries       : {len(queries)} replayed with up to "
              f"{args.concurrency} at a time ({order}; {alone} requests "
              f"that are not reads ran alone)")
        aside = ("added up over the workers, which spend it between their "
                 "requests, within the wall time")
    if args.keep_alive:
        opened = sum(1 for r in in_order if r.get("opened_connection"))
        twice = sum(1 for r in in_order if r.get("sent_twice"))
        print(f"Connections   : kept open; {opened} opened for "
              f"{len(stats['select'])} reads"
              + (f"; {twice} reads went out a second time, because a kept "
                 f"connection closed before their answer" if twice else ""))
    print(f"Errors        : {error_count}")
    print(f"Wall time     : {wall_time:.1f} s")
    if not sequential and wall_time > 0:
        in_requests = sum(r["duration"] for r in in_order)
        failed = (f"; the {error_count} that failed are not counted"
                  if error_count else "")
        print(f"Throughput    : "
              f"{(len(in_order) - error_count) / wall_time:.1f} requests/s "
              f"(requests that succeeded / wall time{failed})")
        print(f"In flight     : {in_requests / wall_time:.1f} requests on "
              f"average (time in requests / wall time)")
    if check_time:
        print(f"Answer check  : {check_time:.1f} s ({aside})")
    if args.pad_scope > 0 or args.scope_encoding != "from":
        print(f"Scope rewrite : {rewrite_time:.1f} s ({aside})")
    elif args.union_default_graph:  # nothing was rewritten: the time to decide per request
        print(f"Scope check   : {rewrite_time:.1f} s ({aside})")
    for kind in ("select", "update", "other"):
        print_kind_report(kind.upper(), stats[kind],
                          args.query_preview_length,
                          overlapping=not sequential and kind == "select")
    print_timeline(in_order, args.timeline_blocks, overlapping=not sequential)
    if args.results_file:
        print(f"\nPer-query timing and answer records written to "
              f"{args.results_file}")


if __name__ == "__main__":
    main()
