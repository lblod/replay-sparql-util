"""Tests for answers.py, compare_results.py and the request handling of
replay_sparql.py. Run with: python3 -m unittest -v"""

import argparse
import collections
import contextlib
import http.client
import http.server
import io
import json
import os
import re
import signal
import socket
import subprocess
import sys
import threading
import tempfile
import time
import unittest
import urllib.parse
import urllib.request
import concurrent.futures
from unittest import mock

import answers
import compare_results
import replay_sparql
import scope

X = answers.XSD
JSON = "application/sparql-results+json"


def lit(value, datatype=None, lang=None, kind="literal"):
    term = {"type": kind, "value": value}
    if datatype:
        term["datatype"] = datatype
    if lang:
        term["xml:lang"] = lang
    return term


def iri(value):
    return {"type": "uri", "value": value}


def bnode(label):
    return {"type": "bnode", "value": label}


def select(rows, variables=("x",)):
    return json.dumps({"head": {"vars": list(variables)}, "results": {"bindings": rows}}).encode()


def signature(rows, variables=("x",)):
    return answers.answer_signature("select", 200, JSON, select(rows, variables))


class ValueTerms(unittest.TestCase):
    def assert_same_value(self, first, second, strict_equal=False):
        a, b = answers.strict_term(first), answers.strict_term(second)
        self.assertEqual(answers.value_term(a), answers.value_term(b))
        (self.assertEqual if strict_equal else self.assertNotEqual)(a, b)

    def assert_different_value(self, first, second):
        self.assertNotEqual(answers.value_term(answers.strict_term(first)),
                            answers.value_term(answers.strict_term(second)))

    def test_integer_family_is_one_value(self):
        # what Virtuoso, Oxigraph and QLever return for the same stored 7
        self.assert_same_value(lit("7", X + "integer", kind="typed-literal"), lit("7", X + "int"))
        self.assert_same_value(lit("01", X + "integer"), lit("1", X + "int"))
        self.assert_same_value(lit("+5", X + "long"), lit("5", X + "nonNegativeInteger"))

    def test_numbers_compare_by_value_across_types(self):
        self.assert_same_value(lit("1.50", X + "decimal"), lit("1.5", X + "decimal"))
        self.assert_same_value(lit("1", X + "integer"), lit("1.0", X + "decimal"))
        self.assert_same_value(lit("1", X + "integer"), lit("1.0E0", X + "double"))
        self.assert_same_value(lit("-0.0", X + "double"), lit("0", X + "integer"))
        self.assert_same_value(lit("100", X + "integer"), lit("1E2", X + "double"))
        self.assert_different_value(lit("1", X + "integer"), lit("2", X + "integer"))
        self.assert_different_value(lit("1.5", X + "decimal"), lit("1.6", X + "decimal"))

    def test_float_is_compared_in_single_precision(self):
        # Virtuoso widens a stored 0.7 float to a double and prints all its digits
        self.assert_same_value(lit("0.69999998807907104492", X + "float"), lit("0.7", X + "float"))
        self.assert_same_value(lit("0.7", X + "float"), lit("0.7", X + "decimal"))  # QLever
        self.assert_different_value(lit("1.0000001", X + "float"), lit("1", X + "float"))
        term = answers.strict_term(lit("1e39", X + "float"))  # beyond single precision
        self.assertEqual(answers.value_term(term)[0], "literal")

    def test_computed_numbers_are_rounded(self):
        # the same AVG as printed by Virtuoso, Oxigraph and QLever
        self.assert_same_value(lit("27.666666666666667", X + "decimal"), lit("27.666666666666666666", X + "decimal"))
        self.assert_same_value(lit("27.666666666666667", X + "decimal"), lit("27.66666666667", X + "decimal"))
        self.assert_same_value(lit("1.666666666666667", X + "decimal"), lit("1.6666666666666667", X + "double"))
        self.assert_same_value(lit("0.1428571428571", X + "decimal"), lit("0.14285714285714285", X + "double"))
        self.assert_different_value(lit("27.6666", X + "decimal"), lit("27.6667", X + "decimal"))

    def test_integers_are_exact_at_any_size(self):
        self.assert_different_value(lit("1234567890123456789012345678901", X + "integer"),
                                    lit("1234567890123456789012345678902", X + "integer"))
        self.assert_different_value(lit("1234567890123456789012345678.9", X + "decimal"),
                                    lit("1234567890123456789012345679", X + "integer"))
        self.assert_same_value(lit("123456789012345678901234567890", X + "integer"),
                               lit("123456789012345678901234567890.0", X + "decimal"))

    def test_special_floats(self):
        self.assert_same_value(lit("NaN", X + "double"), lit("nan", X + "float"))
        self.assert_same_value(lit("INF", X + "double"), lit("+INF", X + "double"))
        self.assert_different_value(lit("INF", X + "double"), lit("-INF", X + "double"))

    def test_text_that_is_not_a_number_is_kept(self):
        term = answers.strict_term(lit("abc", X + "integer"))
        self.assertEqual(answers.value_term(term), ("literal", "abc", X + "integer", ""))

    def test_datetime_zone_and_fraction(self):
        self.assert_same_value(lit("2026-01-01T00:00:00+00:00", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T02:00:00+02:00", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2025-12-31T22:30:00-01:30", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T00:00:00.000Z", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T00:00:00.250Z", X + "dateTimeStamp"),
                               lit("2026-01-01T00:00:00.25Z", X + "dateTime"))
        self.assert_different_value(lit("2026-01-01T00:00:00.25Z", X + "dateTime"),
                                    lit("2026-01-01T00:00:00Z", X + "dateTime"))

    def test_datetime_without_zone_is_not_utc(self):
        self.assert_different_value(lit("2026-01-01T00:00:00", X + "dateTime"),
                                    lit("2026-01-01T00:00:00Z", X + "dateTime"))

    def test_end_of_day_is_the_next_midnight(self):
        # Oxigraph rewrites 24:00:00, Virtuoso returns it as written
        self.assert_same_value(lit("2026-01-01T24:00:00Z", X + "dateTime"), lit("2026-01-02T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-12-31T24:00:00+02:00", X + "dateTime"),
                               lit("2026-12-31T22:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T24:00:00", X + "dateTime"), lit("2026-01-02T00:00:00", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T24:00:00.000Z", X + "dateTime"),
                               lit("2026-01-02T00:00:00Z", X + "dateTime"))

    def test_datetime_out_of_range_is_kept(self):
        term = answers.strict_term(lit("0000-01-01T00:00:00Z", X + "dateTime"))
        self.assertEqual(answers.value_term(term)[0], "literal")
        term = answers.strict_term(lit("2026-01-01T25:00:00Z", X + "dateTime"))
        self.assertEqual(answers.value_term(term)[0], "literal")

    def test_date(self):
        self.assert_same_value(lit("2026-01-01+00:00", X + "date"), lit("2026-01-01Z", X + "date"))
        self.assert_different_value(lit("2026-01-01", X + "date"), lit("2026-01-01Z", X + "date"))

    def test_boolean(self):
        self.assert_same_value(lit("1", X + "boolean"), lit("true", X + "boolean"))
        self.assert_same_value(lit("0", X + "boolean"), lit("false", X + "boolean"))
        self.assert_different_value(lit("1", X + "boolean"), lit("false", X + "boolean"))

    def test_string_and_language(self):
        self.assert_same_value(lit("abc", X + "string"), lit("abc"))
        self.assert_same_value(lit("hallo", lang="NL"), lit("hallo", lang="nl"))
        self.assert_different_value(lit("hallo", lang="nl"), lit("hallo", lang="fr"))
        self.assert_different_value(lit("hallo", lang="nl"), lit("hallo"))
        self.assert_different_value(lit("1"), lit("1", X + "integer"))

    def test_json_dialect_is_not_a_difference(self):
        virtuoso = {"type": "typed-literal", "value": "7", "datatype": X + "integer"}
        self.assert_same_value(virtuoso, lit("7", X + "integer"), strict_equal=True)
        self.assert_same_value({"type": "literal", "value": "a", "lang": "nl"}, lit("a", lang="nl"),
                               strict_equal=True)
        self.assertEqual(answers.strict_term({"type": "literal", "value": 7}), ("literal", "7", "", ""))
        # Virtuoso writes blank nodes of graph answers as IRIs that start with "_:"
        self.assertEqual(answers.strict_term(iri("_:vb10006")), ("bnode", "_:vb10006"))

    def test_iris(self):
        self.assert_different_value(iri("http://ex/a"), lit("http://ex/a"))
        self.assert_different_value(iri("http://ex/a"), iri("http://ex/b"))


class Signatures(unittest.TestCase):
    def test_row_order_is_ignored(self):
        first = signature([{"x": iri("http://ex/a")}, {"x": iri("http://ex/b")}])
        second = signature([{"x": iri("http://ex/b")}, {"x": iri("http://ex/a")}])
        self.assertEqual(first, second)
        self.assertEqual(first["rows"], 2)
        self.assertEqual(first["answer"], "rows")

    def test_notation_changes_strict_hash_only(self):
        first = signature([{"x": lit("7", X + "integer", kind="typed-literal")}])
        second = signature([{"x": lit("7", X + "int")}])
        self.assertNotEqual(first["strict_hash"], second["strict_hash"])
        self.assertEqual(first["value_hash"], second["value_hash"])

    def test_duplicates_change_value_hash_but_not_set_hash(self):
        once = signature([{"x": iri("http://ex/a")}])
        twice = signature([{"x": iri("http://ex/a")}, {"x": iri("http://ex/a")}])
        self.assertNotEqual(once["value_hash"], twice["value_hash"])
        self.assertEqual(once["set_hash"], twice["set_hash"])
        self.assertEqual((twice["rows"], twice["distinct_rows"]), (2, 1))

    def test_empty_answers_are_equal(self):
        self.assertEqual(signature([]), signature([]))
        self.assertEqual(signature([])["rows"], 0)
        self.assertNotEqual(signature([])["value_hash"], signature([{"x": lit("")}])["value_hash"])

    def test_unbound_variables(self):
        first = signature([{"x": iri("http://ex/a")}], ("x", "y"))
        second = signature([{"x": iri("http://ex/a"), "y": lit("1")}], ("x", "y"))
        self.assertNotEqual(first["value_hash"], second["value_hash"])

    def test_blank_nodes(self):
        two = signature([{"x": bnode("b1")}, {"x": bnode("b2")}])
        other_labels = signature([{"x": bnode("n7")}, {"x": bnode("n8")}])
        same_twice = signature([{"x": bnode("b1")}, {"x": bnode("b1")}])
        one = signature([{"x": bnode("x")}])
        self.assertEqual(two, other_labels)                        # labels do not matter across answers
        self.assertEqual((two["rows"], two["distinct_rows"]), (2, 2))  # ... but tell rows apart within one
        self.assertEqual((same_twice["rows"], same_twice["distinct_rows"]), (2, 1))
        self.assertNotEqual(two["set_hash"], one["set_hash"])
        self.assertEqual(same_twice["set_hash"], one["set_hash"])
        self.assertEqual(two["strict_hash"], same_twice["strict_hash"])  # by position only

    def test_ask(self):
        body = json.dumps({"head": {"link": []}, "boolean": True}).encode()
        self.assertEqual(answers.answer_signature("ask", 200, JSON, body), {"answer": "boolean", "boolean": True})

    def test_construct_as_json_rows_equals_ntriples(self):
        rows = [{"s": iri("http://ex/s"), "p": iri("http://ex/p"),
                 "o": {"type": "typed-literal", "value": "1", "datatype": X + "integer"}},
                {"s": iri("http://ex/s"), "p": iri("http://ex/label"), "o": {"type": "literal", "value": "é \"q\"", "lang": "nl"}},
                {"s": iri("http://ex/s"), "p": iri("http://ex/has"), "o": iri("_:vb10006")},
                {"s": iri("_:vb10006"), "p": iri("http://ex/label"), "o": lit("x")}]
        virtuoso = answers.answer_signature("construct", 200, JSON, select(rows, ("s", "p", "o")))
        ntriples = ('<http://ex/s> <http://ex/label> "\\u00E9 \\"q\\""@NL .\r\n'
                    '<http://ex/s> <http://ex/p> "1"^^<%sint> .\r\n'
                    '<http://ex/s> <http://ex/has> _:b0 .\n'
                    '_:b0 <http://ex/label> "x" .\n' % X).encode()
        other = answers.answer_signature("construct", 200, "application/n-triples", ntriples)
        self.assertEqual(virtuoso["answer"], "triples")
        self.assertEqual(other["answer"], "triples")
        self.assertEqual(virtuoso["rows"], 4)
        self.assertEqual(virtuoso["value_hash"], other["value_hash"])
        self.assertNotEqual(virtuoso["strict_hash"], other["strict_hash"])

    def test_json_numbers_keep_their_digits(self):
        body = ('{"head": {"vars": ["x"]}, "results": {"bindings": [{"x": {"type": "typed-literal", '
                '"datatype": "%sdecimal", "value": 1.50}}]}}' % X).encode()
        self.assertEqual(answers.answer_signature("select", 200, JSON, body)["value_hash"],
                         signature([{"x": lit("1.5", X + "decimal")}])["value_hash"])

    def test_ntriples_terms(self):
        text = ('_:b0 <http://ex/p> _:b1 .\n'
                '# a comment\n\n'
                '<http://ex/s> <http://ex/p> "line\\nbreak \\\\ slash" .\n'
                '<http://ex/s> <http://ex/p> <http://ex/o> <http://ex/graph> .\n')
        rows = list(answers.triple_rows(text))
        self.assertEqual(len(rows), 3)
        self.assertEqual(rows[0], (("o", ("bnode", "b1")), ("p", ("iri", "http://ex/p")), ("s", ("bnode", "b0"))))
        self.assertEqual(rows[1][0], ("o", ("literal", "line\nbreak \\ slash", "", "")))
        self.assertEqual(rows[2][0], ("o", ("iri", "http://ex/o")))

    def test_ntriples_lines_end_at_line_feed_only(self):
        for separator in ("\u2028", "\u2029", "\x85", "\x0b", "\x0c", "\x1c"):
            body = ('<http://ex/s> <http://ex/p> "a%sb" .\n' % separator).encode()
            result = answers.answer_signature("construct", 200, "application/n-triples", body)
            self.assertEqual(result.get("rows"), 1, repr(separator))

    def test_body_that_is_not_an_answer(self):
        cut_off = b'{"head": {"vars": ["x"]}, "results": {"bindings": [{"x": {"type": "uri", "va'
        result = answers.answer_signature("select", 200, JSON, cut_off)
        self.assertIn("body_error", result)
        self.assertNotIn("rows", result)
        self.assertEqual(answers.error_class(200, None, result["body_error"]), "invalid-body")
        turtle = b"@prefix ex: <http://ex/> .\nex:s ex:p ex:o .\n"
        result = answers.answer_signature("construct", 200, "text/turtle", turtle)
        self.assertEqual(result["body_error"], "line 1 is not a plain triple")  # no data in the message
        self.assertIn("body_error", answers.answer_signature("select", 200, "text/html", b"<html>error</html>"))
        self.assertIn("body_error", answers.answer_signature("select", 200, "application/json", b'{"status": "ERROR"}'))
        self.assertIn("body_error", answers.answer_signature("select", 200, JSON, b"[1, 2]"))
        self.assertIn("body_error", answers.answer_signature("select", 200, JSON, b""))

    def test_timeout_reported_inside_the_body(self):
        qlever = (b'{"head": {"vars": ["x"]}, "results": {"bindings": [{"x": {"type": "uri", "value": "http://ex/a"}},\n'
                  b' !!!!>># An error has occurred while exporting. The error message was:\nOperation timed out.')
        result = answers.answer_signature("select", 200, JSON, qlever)
        self.assertIn(answers.TIMEOUT_IN_BODY, result["body_error"])
        self.assertEqual(answers.error_class(200, None, result["body_error"]), "timeout")
        self.assertNotIn("http://ex/a", result["body_error"])

    def test_large_answers_are_skipped(self):
        body = select([{"x": iri("http://ex/a")}])
        result = answers.answer_signature("select", 200, JSON, body, max_bytes=10)
        self.assertEqual(list(result), ["answer_skipped"])
        self.assertIn("rows", answers.answer_signature("select", 200, JSON, body, max_bytes=0))

    def test_failed_request_has_no_signature(self):
        self.assertEqual(answers.answer_signature("select", 400, "text/plain", b"syntax error"), {})
        self.assertEqual(answers.answer_signature("select", None, None, b""), {})

    def test_error_class(self):
        self.assertIsNone(answers.error_class(200, None))
        self.assertEqual(answers.error_class(200, None, "not json"), "invalid-body")
        self.assertEqual(answers.error_class(None, "timed out"), "timeout")
        self.assertEqual(answers.error_class(None, "Connection refused"), "connection")
        self.assertEqual(answers.error_class(None, "incomplete response: IncompleteRead(46 bytes read)"), "incomplete")
        self.assertEqual(answers.error_class(429, '{ "exception": "Operation timed out.", "query": "SELECT"'), "timeout")
        self.assertEqual(answers.error_class(400, "error at 1:23: expected ..."), "rejected")
        self.assertEqual(answers.error_class(403, "requires a valid access token"), "auth")
        self.assertEqual(answers.error_class(406, "accept header"), "not-acceptable")
        self.assertEqual(answers.error_class(302, "a redirect to http://elsewhere/, not followed"), "redirect")
        self.assertEqual(answers.error_class(500, "custom function is not supported"), "server-error")
        self.assertEqual(answers.error_class(500, "Virtuoso 42000 Error The estimated execution time 900 (sec) "
                                                  "exceeds the limit of 400 (sec). SPARQL query: select"), "timeout")

    def test_error_class_ignores_the_echoed_query(self):
        virtuoso = ("Virtuoso 37000 Error SP030: SPARQL compiler, line 3: syntax error at ')' "
                    "SPARQL query: SELECT ?job WHERE { ?job ext:timeout ?t . ?x ext:cancelled ?y FILTER(?t > ) }")
        qlever = ('{ "exception": "Invalid SPARQL query: mismatched input", "query": "SELECT ?job WHERE '
                  '{ ?job ext:timed out", "status": "ERROR" }')
        self.assertEqual(answers.error_class(400, virtuoso), "rejected")
        self.assertEqual(answers.error_class(400, qlever), "rejected")

    def test_result_cut(self):
        cut = answers.result_cut
        self.assertEqual(cut("SELECT ?s WHERE { ?s ?p ?o } LIMIT 10"), {"limit": 10, "offset": 0, "inner": False})
        self.assertEqual(cut("select ?s where { ?s ?p ?o } offset 5"), {"limit": None, "offset": 5, "inner": False})
        self.assertEqual(cut("SELECT ?s WHERE { ?s ?p ?o } GROUP BY ?s LIMIT 20 OFFSET 0"),
                         {"limit": 20, "offset": 0, "inner": False})
        self.assertIsNone(cut("SELECT ?s WHERE { ?s ?p ?o } ORDER BY ?s LIMIT 10"))
        self.assertIsNone(cut("SELECT ?s WHERE { ?s ?p ?o }"))
        self.assertIsNone(cut(None))
        self.assertIsNone(cut("DESCRIBE <http://ex/a>"))
        # an ORDER BY inside a subquery does not order the outer LIMIT
        self.assertEqual(cut("SELECT ?s ?l WHERE { { SELECT ?s WHERE { ?s a ?t } ORDER BY DESC(?s) } ?s ?p ?l } LIMIT 3"),
                         {"limit": 3, "offset": 0, "inner": False})
        # an unordered LIMIT inside a subquery, also under an outer ORDER BY
        self.assertEqual(cut("SELECT ?m WHERE { { SELECT ?m WHERE { ?m a ?t } LIMIT 30 } ?m ?p ?o } ORDER BY ?m"),
                         {"limit": None, "offset": 0, "inner": True})
        self.assertIsNone(cut("SELECT ?m WHERE { { SELECT ?m WHERE { ?m a ?t } ORDER BY ?m LIMIT 30 } ?m ?p ?o }"))
        # the words inside strings, IRIs and comments do not count
        self.assertIsNone(cut('SELECT ?s WHERE { ?s <http://ex/limit> "at most limit 5 } here" } # limit 3'))
        self.assertIsNone(cut("# limit 5\nSELECT ?s WHERE { ?s ?p '''limit 7 } offset 2''' }"))


class Verdicts(unittest.TestCase):
    def record(self, rows=None, sparql="SELECT ?x WHERE { ?s ?p ?x }", status=200, error=None, kind="select", **extra):
        record = {"seq": 1, "_id": "a", "kind": kind, "status": status, "error": error,
                  "sparql": sparql, "duration_ms": 1.0}
        answer = {}
        if rows is not None:
            answer = signature(rows)
        record.update(answer)
        record["error_class"] = answers.error_class(status, error, answer.get("body_error"))
        record.update(extra)
        return record

    def verdict(self, first, second, sparql="SELECT ?x WHERE { ?s ?p ?x }"):
        return compare_results.verdict(self.record(first, sparql=sparql), self.record(second, sparql=sparql))

    def test_a_request_of_an_unknown_kind_is_not_timed_when_load_or_connections_differ(self):
        # every replay sends it alone and over a new connection, so those settings do not reach it
        row = {"x": iri("http://ex/a")}
        files = {"a": self.record([row]),
                 "b": dict(self.record([row], sparql="FROBNICATE <http://g/1>", kind="other"), _id="b", seq=2)}
        plain, kept, four = {"concurrency": 1}, {"concurrency": 1, "keep_alive": True}, {"concurrency": 4}
        for first, second, untimed in ((plain, plain, 0), (kept, kept, 0), (four, four, 0), ({}, None, 0),
                                       (plain, kept, 1), (plain, four, 1), (four, {"concurrency": 8}, 1),
                                       (four, dict(four, keep_alive=True), 1)):
            result = compare_results.compare(dict(files), dict(files), first, second)
            self.assertEqual((result["untimed_alone"], result["timing"]["reads"]), (untimed, 2 - untimed),
                             (first, second))

    def test_in_flight_is_the_time_in_requests_over_the_time_they_span(self):
        def record(second, duration_ms):
            return {"replayed_at": "2026-10-14T11:52:%06.3fZ" % second, "duration_ms": duration_ms}
        self.assertAlmostEqual(compare_results.in_flight([record(0, 1000), record(0, 1000)]), 2.0)
        self.assertAlmostEqual(compare_results.in_flight([record(0, 1000), record(1, 1000)]), 1.0)
        self.assertAlmostEqual(compare_results.in_flight([record(0, 500), record(1.5, 500)]), 0.5)
        self.assertIsNone(compare_results.in_flight([record(0, 1000), {"duration_ms": 5.0}]))
        self.assertIsNone(compare_results.in_flight([]))

    def test_reads(self):
        a, b = {"x": iri("http://ex/a")}, {"x": iri("http://ex/b")}
        self.assertEqual(self.verdict([a], [a]), compare_results.IDENTICAL)
        self.assertEqual(self.verdict([{"x": lit("7", X + "integer")}], [{"x": lit("7", X + "int")}]),
                         compare_results.NOTATION)
        self.assertEqual(self.verdict([a, a], [a]), compare_results.DUPLICATES)
        self.assertEqual(self.verdict([a], [b]), compare_results.DIFFERENT)
        self.assertEqual(self.verdict([a], []), compare_results.DIFFERENT)
        self.assertEqual(self.verdict([{"x": bnode("b1")}, {"x": bnode("b2")}], [{"x": bnode("x")}]),
                         compare_results.DIFFERENT)
        self.assertEqual(self.verdict([{"x": bnode("b1")}, {"x": bnode("b1")}], [{"x": bnode("x")}]),
                         compare_results.DUPLICATES)

    def test_limit_without_order(self):
        a, b = {"x": iri("http://ex/a")}, {"x": iri("http://ex/b")}
        cut_applied = "SELECT ?x WHERE { ?s ?p ?x } LIMIT 1"
        self.assertEqual(self.verdict([a], [b], cut_applied), compare_results.UNORDERED)
        self.assertEqual(self.verdict([a], [], cut_applied), compare_results.DIFFERENT)
        # fewer rows than the LIMIT came back: the whole result, so the difference is real
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } LIMIT 100"), compare_results.DIFFERENT)
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } GROUP BY ?x LIMIT 20 OFFSET 0"),
                         compare_results.DIFFERENT)
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } LIMIT 20 OFFSET 20"),
                         compare_results.UNORDERED)
        # a cut inside a subquery: the outer row count says nothing
        inner = "SELECT ?x WHERE { { SELECT ?x WHERE { ?x a ?t } LIMIT 30 } ?x ?p ?o }"
        self.assertEqual(self.verdict([a], [b], inner), compare_results.UNORDERED)
        self.assertEqual(self.verdict([a, b], [b], inner), compare_results.UNORDERED)
        self.assertEqual(self.verdict([a], [a], inner), compare_results.IDENTICAL)
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x LIMIT 1"),
                         compare_results.DIFFERENT)

    def test_failures(self):
        ok = self.record([{"x": iri("http://ex/a")}])
        bad = self.record(status=400, error="syntax error")
        self.assertEqual(compare_results.verdict(ok, bad), compare_results.FAILED_CANDIDATE)
        self.assertEqual(compare_results.verdict(bad, ok), compare_results.FAILED_BASELINE)
        self.assertEqual(compare_results.verdict(bad, bad), compare_results.FAILED_BOTH)
        broken = self.record(body_error="cut off", error_class="invalid-body")
        self.assertEqual(compare_results.verdict(ok, broken), compare_results.FAILED_CANDIDATE)

    def test_updates_and_unchecked(self):
        done = self.record(kind="update", sparql="INSERT DATA { }")
        refused = self.record(kind="update", status=403, error="no token")
        self.assertEqual(compare_results.verdict(done, done), compare_results.UPDATE_OK)
        self.assertEqual(compare_results.verdict(done, refused), compare_results.FAILED_CANDIDATE)
        old = {"seq": 1, "_id": "a", "kind": "select", "status": 200, "error": None, "sparql": "SELECT * WHERE {}"}
        self.assertEqual(compare_results.verdict(old, old), compare_results.NOT_CHECKED)
        skipped = self.record(answer_skipped="body of 9 bytes is above the limit of 1")
        self.assertEqual(compare_results.verdict(self.record([]), skipped), compare_results.NOT_CHECKED)

    def test_ask(self):
        yes = {"kind": "select", "status": 200, "error": None, "error_class": None, "answer": "boolean", "boolean": True}
        no = dict(yes, boolean=False)
        self.assertEqual(compare_results.verdict(yes, yes), compare_results.IDENTICAL)
        self.assertEqual(compare_results.verdict(yes, no), compare_results.DIFFERENT)


class StateDivergence(unittest.TestCase):
    def read(self, key, seq, count):
        record = {"seq": seq, "_id": key, "kind": "select", "status": 200, "error": None, "error_class": None,
                  "sparql": "SELECT (COUNT(*) AS ?c) WHERE { ?s ?p ?o }", "duration_ms": 1.0}
        record.update(signature([{"x": lit(str(count), X + "integer")}]))
        return record

    def update(self, key, seq, status=200):
        return {"seq": seq, "_id": key, "kind": "update", "status": status, "error": None if status == 200 else "refused",
                "error_class": None if status == 200 else "rejected", "sparql": "INSERT DATA { }", "duration_ms": 1.0}

    def files(self, baseline, candidate):
        return ({record["_id"]: record for record in baseline}, {record["_id"]: record for record in candidate})

    def test_update_failed_on_one_side(self):
        result = compare_results.compare(*self.files(
            [self.update("u", 1), self.read("r", 2, 101)],
            [self.update("u", 1, status=400), self.read("r", 2, 100)]))
        self.assertEqual(result["state_divergence"]["seq"], 1)
        self.assertEqual(result["state_divergence"]["cause"], compare_results.FAILED_CANDIDATE)
        self.assertEqual(result["different_after_divergence"], 1)
        self.assertEqual(result["reads"][compare_results.DIFFERENT], 1)
        self.assertIsNone(result["timing"])

    def test_update_only_in_baseline(self):
        result = compare_results.compare(*self.files(
            [self.update("es-1", 1), self.read("es-2", 2, 101), self.read("es-3", 3, 101)],
            [self.read("es-2", 1, 100), self.read("es-3", 2, 100), self.read("es-4", 3, 100)]))
        self.assertEqual(result["state_divergence"]["_id"], "es-1")
        self.assertIn("baseline only", result["state_divergence"]["cause"])
        self.assertEqual(result["different_after_divergence"], 2)

    def test_update_only_in_candidate(self):
        result = compare_results.compare(*self.files(
            [self.read("a", 1, 100), self.read("b", 2, 100)],
            [self.read("a", 1, 100), self.update("extra", 2), self.read("b", 3, 101)]))
        self.assertEqual(result["state_divergence"]["_id"], "extra")
        self.assertEqual(result["state_divergence"]["file"], "candidate")
        self.assertEqual(result["different_after_divergence"], 1)

    def test_unmatched_updates_that_change_nothing(self):
        # a failed extra update, and one after the last matched request
        result = compare_results.compare(*self.files(
            [self.update("failed", 1, status=400), self.read("a", 2, 100)],
            [self.read("a", 1, 100), self.update("late", 2)]))
        self.assertIsNone(result["state_divergence"])
        self.assertEqual(result["reads"][compare_results.IDENTICAL], 1)

    def test_same_id_with_another_query_is_refused(self):
        first, second = self.read("w-1", 1, 100), self.read("w-1", 1, 100)
        second["sparql"] = "ASK { ?s ?p ?o }"
        with self.assertRaises(SystemExit):
            compare_results.compare({"w-1": first}, {"w-1": second})

    def report(self, result, baseline_meta=None, candidate_meta=None):
        result["baseline_meta"], result["candidate_meta"] = baseline_meta, candidate_meta
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            compare_results.print_report(argparse.Namespace(baseline="a.jsonl", candidate="b.jsonl",
                                                             examples=0, preview=0), result)
        return output.getvalue()

    def test_two_files_without_updates(self):
        # the same reads before and after a run that writes: no update is in either file
        text = self.report(compare_results.compare(*self.files(
            [self.read("a", 1, 100), self.read("b", 2, 100)], [self.read("a", 1, 100), self.read("b", 2, 101)])))
        self.assertIn("State: neither file contains updates.", text)
        self.assertNotIn("missed write", text)
        text = self.report(compare_results.compare(*self.files(
            [self.update("u", 1), self.read("b", 2, 100)], [self.update("u", 1), self.read("b", 2, 101)])))
        self.assertIn("not explained by a missed write", text)
        # an update that only one file holds and that changed nothing: the files do contain updates
        for baseline, candidate in (([self.update("u", 1, status=400), self.read("b", 2, 100)], [self.read("b", 1, 101)]),
                                    ([self.read("b", 1, 100)], [self.read("b", 1, 101), self.update("late", 2)])):
            text = self.report(compare_results.compare(*self.files(baseline, candidate)))
            self.assertNotIn("neither file contains updates", text)
            self.assertIn("State: no update took effect on one store only before the reads compared here", text)

    def test_replay_without_answer_check_is_named(self):
        unchecked = {"seq": 1, "_id": "a", "kind": "select", "status": 200, "error": None, "error_class": None,
                     "sparql": "ASK { ?s ?p ?o }", "duration_ms": 1.0}
        result = compare_results.compare({"a": self.read("a", 1, 100)}, {"a": dict(unchecked, sparql=self.read("a", 1, 1)["sparql"])})
        self.assertEqual(result["reads"][compare_results.NOT_CHECKED], 1)
        self.assertIsNone(result["timing"])
        text = self.report(result, {"answer_check": True}, {"answer_check": False})
        self.assertIn("Note      : the candidate replay ran with --no-answer-check.", text)
        self.assertNotIn("Note      :", self.report(result, {"answer_check": True}, {}))

    def test_reads_with_another_scope_get_their_own_timing(self):
        def read(key, seq, milliseconds, **marks):
            return dict(self.read(key, seq, 100), duration_ms=milliseconds, **marks)
        baseline = [read("scoped-1", 1, 10.0), read("scoped-2", 2, 20.0), read("sudo", 3, 500.0),
                    read("refused", 4, 30.0, scope="unsupported: SELECT *", padded=True)]
        candidate = [read("scoped-1", 1, 40.0, padded=True), read("scoped-2", 2, 100.0, padded=True, scope="rewritten"),
                     read("sudo", 3, 500.0), read("refused", 4, 30.0, scope="unsupported: SELECT *", padded=True)]
        result = compare_results.compare(*self.files(baseline, candidate))
        self.assertEqual(result["timing"]["reads"], 4)
        self.assertEqual(result["timing_other_scope"]["reads"], 2)  # not the read without FROM, nor the one padded in both
        self.assertEqual(result["timing_other_scope"]["baseline"]["total_ms"], 30.0)
        self.assertEqual(result["timing_other_scope"]["candidate"]["total_ms"], 140.0)
        text = self.report(result, {"pad_scope": 0}, {"pad_scope": 100, "pad_graphs": "known.txt"})
        self.assertIn("scope padded with 100 graphs from known.txt", text)
        self.assertIn("Of those, the 2 reads whose scope was sent differently in the two replays:", text)
        # every timed read changed, or none did: one table says it all
        self.assertIsNone(compare_results.compare(*self.files(baseline[:2], candidate[:2]))["timing_other_scope"])
        self.assertIsNone(compare_results.compare(*self.files(baseline, baseline))["timing_other_scope"])

    def test_the_scope_is_compared_as_it_was_sent(self):
        scoped = "SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o }"

        def read(key, seq, sparql, **marks):
            return dict(self.read(key, seq, 100), sparql=sparql, **marks)

        def other_scope(baseline, candidate, baseline_meta, candidate_meta):
            result = compare_results.compare(*self.files(baseline, candidate), baseline_meta, candidate_meta)
            return result["timing_other_scope"] and result["timing_other_scope"]["reads"]
        sudo = read("sudo", 2, "SELECT ?s WHERE { ?s ?p ?o }")
        padded = [read("scoped", 1, scoped, padded=True), sudo]
        hundred = {"pad_scope": 100, "pad_graphs": None, "scope_encoding": "from"}
        # both replays padded the read, but not with the same graphs
        self.assertEqual(other_scope(padded, padded, dict(hundred, pad_scope=20), hundred), 1)
        self.assertEqual(other_scope(padded, padded, hundred, dict(hundred, pad_graphs="/data/known.txt")), 1)
        self.assertIsNone(other_scope(padded, padded, dict(hundred, pad_graphs="known.txt"),
                                      dict(hundred, pad_graphs="/data/known.txt")))
        self.assertIsNone(other_scope(padded, padded, hundred, dict(hundred)))
        # both rewrote it, in another encoding
        rewritten = [read("scoped", 1, scoped, scope="rewritten"), sudo]
        plain = {"pad_scope": 0, "pad_graphs": None}
        self.assertEqual(other_scope(rewritten, rewritten, dict(plain, scope_encoding="filter"),
                                     dict(plain, scope_encoding="union")), 1)
        self.assertIsNone(other_scope(rewritten, rewritten, dict(plain, scope_encoding="filter"),
                                      dict(plain, scope_encoding="filter")))
        self.assertEqual(other_scope([read("scoped", 1, scoped), sudo], rewritten, None, None), 1)  # files without a header


class Replay(unittest.TestCase):
    def test_query_form(self):
        prologue = "# comment\nBASE <http://ex/> PREFIX ex: <http://ex/> "
        self.assertEqual(replay_sparql.first_keyword(prologue + "CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o }"), "construct")
        self.assertEqual(replay_sparql.classify(prologue + "ask { ?s ?p ?o }"), "select")
        self.assertEqual(replay_sparql.classify("WITH <http://ex/g> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o }"), "update")
        self.assertEqual(replay_sparql.classify("define sql:big-data-const 0 SELECT * WHERE {}"), "other")

    def test_report_keeps_failures_out_of_the_durations(self):
        def record(number, seconds, error_class=None):
            return {"_id": "r%d" % number, "event_start": None, "duration": seconds, "status": 200 if not error_class else 400,
                    "error": None if not error_class else "refused", "error_class": error_class,
                    "sparql": "SELECT * WHERE {}"}
        records = [record(1, 0.001), record(2, 0.002), record(3, 0.010),
                   record(4, 0.0005, "rejected"), record(5, 30.0, "timeout")]
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            replay_sparql.print_kind_report("SELECT", records, 40)
        lines = [line.strip() for line in output.getvalue().splitlines()]
        self.assertIn("total duration : 30013.5 ms", lines)
        self.assertIn("succeeded      : 3 in 13.0 ms", lines)
        self.assertIn("failed         : 2 in 30000.5 ms (rejected=1, timeout=1)", lines)
        self.assertIn("median       : 2.0 ms", lines)
        self.assertIn("p95          : 10.0 ms", lines)
        self.assertIn("max duration : 10.0 ms", lines)

    def test_percentiles_are_nearest_rank(self):
        ten = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
        self.assertEqual(answers.percentile(ten, 0.5), 5)  # an even number of values: the lower middle one
        self.assertEqual(answers.percentile([1, 2, 3, 4], 0.5), 2)
        self.assertEqual(answers.percentile([1, 2, 3], 0.5), 2)
        self.assertEqual(answers.percentile(ten, 0.95), 10)
        self.assertEqual(answers.percentile([7], 0.99), 7)
        sixty = list(range(1, 61))
        self.assertEqual(answers.percentile(sixty, 0.95), 57)
        self.assertEqual(answers.percentile(sixty, 0.99), 60)  # fewer than 100 values: the largest
        self.assertEqual(answers.percentile(list(range(1, 201)), 0.99), 198)

    def test_reports_use_the_nearest_rank(self):
        def record(number):
            return {"seq": number, "_id": "r%d" % number, "event_start": None, "duration": number / 1000, "status": 200,
                    "error": None, "error_class": None, "sparql": "ASK {}", "kind": "select"}

        def lines(records):
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                replay_sparql.print_kind_report("SELECT", records, 40)
            return [line.strip() for line in output.getvalue().splitlines()]
        four = [record(number) for number in (1, 2, 3, 4)]
        self.assertIn("median       : 2.0 ms", lines(four))
        self.assertIn("p99          : 60.0 ms", lines([record(number) for number in range(1, 61)]))
        self.assertEqual(replay_sparql.timeline(four, 1)[0]["read_median"], 0.002)
        self.assertEqual(compare_results.timing([(n, n) for n in (1, 2, 3, 4)])["baseline"]["median_ms"], 2)
        rows = compare_results.timeline_rows([(False, compare_results.IDENTICAL, n, n) for n in (1, 2, 3, 4)], 1)
        self.assertEqual(rows[0]["baseline_median_ms"], 2)

    def test_incomplete_response_is_a_failed_request(self):
        with mock.patch.object(urllib.request, "urlopen", side_effect=http.client.IncompleteRead(b"partial", 100)):
            duration, status, error, content_type, body, limits = replay_sparql.replay_query(
                "http://store.invalid/sparql", "SELECT * WHERE {}", "select", 5)
        self.assertIsNone(status)
        self.assertEqual((body, limits), (b"", {}))
        self.assertEqual(answers.error_class(status, error), "incomplete")

    def test_queries_file(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "list.jsonl")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(json.dumps({"_id": "a", "sparql": "ASK {}", "original_method": "POST"}) + "\n\n")
                handle.write(json.dumps({"sparql": "SELECT * WHERE {}"}) + "\n")
            records = replay_sparql.load_queries_file(path)
            self.assertEqual([record["_id"] for record in records], ["a", "line-3"])
            self.assertEqual(records[0]["method"], "POST")
            with open(path, "a", encoding="utf-8") as handle:
                handle.write(json.dumps({"_id": "a", "sparql": "ASK {}"}) + "\n")
            with self.assertRaises(SystemExit):
                replay_sparql.load_queries_file(path)


class FakeServices(http.server.BaseHTTPRequestHandler):
    """Elasticsearch as the tool uses it (index list, point in time, paged search)
    plus a SPARQL endpoint that answers every request with an empty result."""
    hits = []
    searches = []
    sparql_requests = 0
    sparql_bodies = []

    def log_message(self, *args):
        pass

    def reply(self, payload, content_type="application/json"):
        body = json.dumps(payload).encode()
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        self.reply([{"index": "http-log-2026.10.13", "creation.date": "1"},
                    {"index": "http-log-2026.10.14", "creation.date": "2"},
                    {"index": "stats-2026.10.14", "creation.date": "3"}])

    def do_DELETE(self):
        self.rfile.read(int(self.headers.get("Content-Length", 0)))
        self.reply({"succeeded": True})

    def do_POST(self):
        body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
        if self.path.startswith("/sparql"):
            type(self).sparql_requests += 1
            type(self).sparql_bodies.append(urllib.parse.parse_qs(body.decode()))
            self.reply({"head": {"vars": ["x"]}, "results": {"bindings": []}}, JSON)
        elif "/_pit" in self.path:
            self.reply({"id": "pit-1"})
        else:
            request = json.loads(body)
            type(self).searches.append(request)
            start = request.get("search_after", [0])[0]
            page = type(self).hits[start:start + request["size"]]
            self.reply({"hits": {"hits": [dict(hit, sort=[start + number])
                                          for number, hit in enumerate(page, 1)]}})


def captured(number, method="POST", sparql=None, url_query=None):
    source = {"event": {"start": "2026-10-14T11:52:%02d.000Z" % number}, "http": {"request": {"method": method}}}
    if sparql is not None:
        source["http"]["request"]["sparql"] = sparql
    if url_query is not None:
        source["url"] = {"query": url_query}
    return {"_id": "es-%d" % number, "_source": source}


class FrozenWorkload(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        FakeServices.hits = [
            captured(1, "GET", ["SELECT * WHERE { ?s ?p ?o }"], "query=SELECT+%2A+WHERE+%7B+%3Fs+%3Fp+%3Fo+%7D"),
            captured(2, sparql="ASK { ?s ?p ?o }"),
            captured(3, sparql={"content": "INSERT DATA { }", "bytes": 15}),
            captured(4, url_query="update=DELETE%20DATA%20%7B%20%7D"),
            captured(5, "GET", url_query="query=SELECT%20%3Fs%20WHERE%20%7B%20%3Fs%20a%20%3Ft%20%7D"),
        ]
        cls.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), FakeServices)
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()
        cls.url = "http://127.0.0.1:%d" % cls.server.server_address[1]
        cls.folder = tempfile.TemporaryDirectory()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()
        cls.folder.cleanup()

    def run_tool(self, *arguments):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", *arguments]), contextlib.redirect_stdout(output):
            replay_sparql.main()
        return output.getvalue()

    def lines(self, path):
        with open(path, encoding="utf-8") as handle:
            return [json.loads(line) for line in handle]

    def test_fetch_pages_through_the_capture(self):
        FakeServices.searches.clear()
        records = replay_sparql.fetch_queries(self.url, "http-log-2026.10.14", "virtuoso",
                                              "2026-10-14T12:00:00.000Z", 2, from_iso="2026-10-14T07:00:00.000Z")
        self.assertEqual([record["_id"] for record in records], ["es-1", "es-2", "es-3", "es-4", "es-5"])
        self.assertEqual([record["sparql"] for record in records],
                         ["SELECT * WHERE { ?s ?p ?o }", "ASK { ?s ?p ?o }", "INSERT DATA { }",
                          "DELETE DATA { }", "SELECT ?s WHERE { ?s a ?t }"])
        self.assertEqual(len(FakeServices.searches), 4)  # three pages and the empty one
        filters = FakeServices.searches[0]["query"]["bool"]["filter"]
        self.assertIn({"range": {"event.start": {"lte": "2026-10-14T12:00:00.000Z",
                                                 "gte": "2026-10-14T07:00:00.000Z"}}}, filters)
        self.assertIn({"term": {"fields.compose_service.keyword": "virtuoso"}}, filters)
        self.assertNotIn("search_after", FakeServices.searches[0])
        self.assertEqual(FakeServices.searches[1]["search_after"], [2])

    def test_export_then_replay_the_same_list(self):
        export = os.path.join(self.folder.name, "requests.jsonl")
        FakeServices.sparql_requests = 0
        output = self.run_tool("--es", self.url, "--from", "2026-10-14T07:00:00", "--until", "2026-10-14T12:00:00",
                               "--export-queries", export, "--target", "http://127.0.0.1:1/unreachable")
        self.assertEqual(FakeServices.sparql_requests, 0)  # nothing was replayed
        exported = self.lines(export)
        meta = exported[0]["_meta"]
        self.assertEqual(meta["source"], {"elasticsearch": self.url, "index": "http-log-*",
                                          "service": "virtuoso", "from": "2026-10-14T07:00:00.000Z",
                                          "until": "2026-10-14T12:00:00.000Z"})
        self.assertEqual(meta["requests"], 5)
        self.assertEqual(len(exported), 6)
        self.assertIn(meta["request_list"], output)

        first = os.path.join(self.folder.name, "first.jsonl")
        second = os.path.join(self.folder.name, "second.jsonl")
        self.run_tool("--queries-file", export, "--target", self.url + "/sparql", "--results-file", first,
                      "--label", "store A 1.0")
        self.run_tool("--queries-file", first, "--target", self.url + "/sparql", "--results-file", second)
        self.assertEqual(FakeServices.sparql_requests, 2 * (5 + 1))  # five requests and the availability probe
        records, first_meta = compare_results.load(first)
        _, second_meta = compare_results.load(second)
        self.assertEqual(list(records), ["es-1", "es-2", "es-3", "es-4", "es-5"])
        self.assertEqual([record["kind"] for record in records.values()],
                         ["select", "select", "update", "update", "select"])
        self.assertEqual(first_meta["label"], "store A 1.0")
        self.assertEqual(first_meta["target"], self.url + "/sparql")
        self.assertEqual(first_meta["request_list"], meta["request_list"])
        self.assertEqual(second_meta["request_list"], meta["request_list"])  # a results file is a request list too

    def test_until_bounds_a_relative_from(self):
        FakeServices.searches.clear()
        export = os.path.join(self.folder.name, "window.jsonl")
        self.run_tool("--es", self.url, "--index", "http-log-*", "--from", "5h", "--until", "2026-10-14T12:06:30",
                      "--limit", "2", "--export-queries", export)
        window = FakeServices.searches[0]["query"]["bool"]["filter"][1]["range"]["event.start"]
        self.assertEqual(window, {"lte": "2026-10-14T12:06:30.000Z", "gte": "2026-10-14T07:06:30.000Z"})
        exported = self.lines(export)
        self.assertEqual(exported[0]["_meta"]["source"]["index"], "http-log-*")
        self.assertEqual(len(exported), 3)

    def test_the_window_decides_which_indices_are_read(self):
        export = os.path.join(self.folder.name, "indices.jsonl")
        self.run_tool("--es", self.url, "--export-queries", export)
        self.assertEqual(self.lines(export)[0]["_meta"]["source"]["index"], "http-log-2026.10.14")  # the most recent
        output = self.run_tool("--es", self.url, "--from", "2026-10-13T23:00:00+02:00", "--until", "2026-10-14T12:00:00",
                               "--export-queries", export)
        source = self.lines(export)[0]["_meta"]["source"]
        self.assertEqual((source["index"], source["from"]), ("http-log-*", "2026-10-13T21:00:00.000Z"))
        self.assertIn("searching http-log-*", output)
        self.run_tool("--es", self.url, "--index", "http-log-2026.10.13", "--from", "1d", "--export-queries", export)
        self.assertEqual(self.lines(export)[0]["_meta"]["source"]["index"], "http-log-2026.10.13")

    def test_a_bad_timestamp_names_its_option(self):
        for option in ("--until", "--from"):
            with self.assertRaises(SystemExit) as stopped:
                self.run_tool("--es", self.url, "--index", "http-log-*", option, "yesterday",
                              "--export-queries", os.path.join(self.folder.name, "never.jsonl"))
            self.assertIn("Invalid %s timestamp 'yesterday'" % option, str(stopped.exception))

    def test_until_alone_warns_about_the_earlier_indices(self):
        export = os.path.join(self.folder.name, "until.jsonl")
        output = self.run_tool("--es", self.url, "--until", "2026-10-14T12:00:00", "--export-queries", export)
        self.assertIn("Warning: requests before the first one in http-log-2026.10.14 are not read", output)
        self.assertNotIn("are not read", self.run_tool("--es", self.url, "--export-queries", export))

    def scoped_list(self):
        listing = os.path.join(self.folder.name, "scoped.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"_id": "scoped", "sparql": "SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o }"}) + "\n")
            handle.write(json.dumps({"_id": "sudo", "sparql": "SELECT ?s WHERE { ?s ?p ?o }"}) + "\n")
        return listing

    def test_a_file_is_replayed_as_a_whole(self):
        for option, value in (("--from", "1h"), ("--until", "yesterday"), ("--index", "http-log-*")):
            with self.assertRaises(SystemExit) as stopped:
                self.run_tool("--queries-file", self.scoped_list(), option, value,
                              "--export-queries", os.path.join(self.folder.name, "never.jsonl"))
            self.assertIn("%s: not possible with --queries-file" % option, str(stopped.exception))

    def test_an_unreadable_padding_file_is_reported(self):
        with self.assertRaises(SystemExit) as stopped:
            self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                          "--pad-scope", "1", "--pad-graphs", os.path.join(self.folder.name, "missing.txt"))
        self.assertIn("--pad-graphs: [Errno 2]", str(stopped.exception))

    def test_reads_that_name_a_padding_graph_are_not_padded(self):
        graphs = os.path.join(self.folder.name, "two.txt")
        with open(graphs, "w", encoding="utf-8") as handle:
            handle.write("http://g/1\nhttp://ex/known\n")
        results = os.path.join(self.folder.name, "fewer.jsonl")
        output = self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                               "--results-file", results, "--pad-scope", "2", "--pad-graphs", graphs)
        self.assertIn("added to the FROM list of 0 reads (1 reads have no FROM list)", output)
        self.assertIn("1 reads were sent as captured: too few padding graphs left, the query names some already", output)
        scoped, sudo = self.lines(results)[1:]
        self.assertEqual((scoped.get("padded"), scoped.get("pad_note")), (None, scope.TOO_FEW))
        self.assertEqual((sudo.get("padded"), sudo.get("pad_note")), (None, None))

    def test_failed_rewritten_reads_are_counted(self):
        send = replay_sparql.replay_query

        def reject_rewritten(target, sparql, *arguments, **options):
            if "?__g" in sparql:
                return 0.001, 400, "rejected", "text/plain", b"", {}
            return send(target, sparql, *arguments, **options)
        with mock.patch.object(replay_sparql, "replay_query", side_effect=reject_rewritten):
            output = self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                                   "--scope-encoding", "filter")
        self.assertIn("1 of the rewritten reads failed", output)

    def test_rewriting_is_not_in_the_wall_time(self):
        rewrite = scope.rewrite_scope

        def slow(*arguments):
            time.sleep(0.25)
            return rewrite(*arguments)
        with mock.patch.object(scope, "rewrite_scope", side_effect=slow):
            output = self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                                   "--scope-encoding", "filter")
        seconds = {name: float(value) for name, value in re.findall(r"(Wall time|Scope rewrite) +: ([\d.]+) s", output)}
        self.assertGreaterEqual(seconds["Scope rewrite"], 0.5)  # two reads
        self.assertLess(seconds["Wall time"], 0.4)

    def test_an_empty_list_is_reported(self):
        empty = os.path.join(self.folder.name, "empty.jsonl")
        open(empty, "w", encoding="utf-8").close()
        output = self.run_tool("--queries-file", empty, "--export-queries", os.path.join(self.folder.name, "none.jsonl"))
        self.assertIn("Warning: the request list is empty.", output)

    def test_results_are_on_disk_while_the_replay_runs(self):
        results = os.path.join(self.folder.name, "live.jsonl")
        listing = os.path.join(self.folder.name, "three.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            for number in (1, 2, 3):
                handle.write(json.dumps({"_id": "q-%d" % number, "sparql": "ASK { ?s ?p ?o }"}) + "\n")
        on_disk, send = [], replay_sparql.replay_query

        def spy(*arguments, **options):
            if os.path.exists(results):
                with open(results, encoding="utf-8") as handle:
                    on_disk.append(len(handle.readlines()))
            return send(*arguments, **options)

        with mock.patch.object(replay_sparql, "replay_query", side_effect=spy):
            self.run_tool("--queries-file", listing, "--target", self.url + "/sparql", "--results-file", results)
        # the header, then one more line with every request: a replay that is killed keeps them
        self.assertEqual(on_disk, [1, 2, 3])

    def test_reads_only_leaves_the_updates_out(self):
        listing = os.path.join(self.folder.name, "mixed.jsonl")
        unrecognised = "DEFINE sql:log-enable 3 WITH <http://g/1> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o }"
        with open(listing, "w", encoding="utf-8") as handle:
            for number, sparql in enumerate(["ASK { ?s ?p ?o }", "INSERT DATA { }", "SELECT * WHERE { ?s ?p ?o }",
                                             unrecognised], 1):
                handle.write(json.dumps({"_id": "m-%d" % number, "sparql": sparql}) + "\n")
        full = os.path.join(self.folder.name, "full.jsonl")
        reads = os.path.join(self.folder.name, "reads.jsonl")
        self.run_tool("--queries-file", listing, "--target", self.url + "/sparql", "--results-file", full)
        FakeServices.sparql_bodies.clear()
        output = self.run_tool("--queries-file", listing, "--target", self.url + "/sparql", "--results-file", reads,
                               "--reads-only")
        self.assertIn("left out 1 updates and 1 requests of another kind", output)
        self.assertNotIn(unrecognised, [body.get("query", [None])[0] for body in FakeServices.sparql_bodies])
        full_records, full_meta = compare_results.load(full)
        read_records, read_meta = compare_results.load(reads)
        self.assertEqual(list(full_records), ["m-1", "m-2", "m-3", "m-4"])
        self.assertEqual(full_records["m-4"]["kind"], "other")
        self.assertEqual(list(read_records), ["m-1", "m-3"])
        self.assertTrue(read_meta["reads_only"])
        self.assertFalse(full_meta["reads_only"])
        self.assertNotEqual(read_meta["request_list"], full_meta["request_list"])
        self.assertRegex(read_records["m-1"]["replayed_at"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{3}Z$")

    def test_request_list_id(self):
        a, b = {"_id": "1", "sparql": "ASK {}"}, {"_id": "2", "sparql": "ASK {}"}
        self.assertEqual(replay_sparql.request_list_id([a, b]), replay_sparql.request_list_id([dict(a), dict(b)]))
        self.assertNotEqual(replay_sparql.request_list_id([a, b]), replay_sparql.request_list_id([b, a]))
        self.assertNotEqual(replay_sparql.request_list_id([a, b]), replay_sparql.request_list_id([a]))

    def test_compare_warns_about_different_lists(self):
        result = compare_results.compare({}, {})
        result["baseline_meta"] = {"request_list": "aaaa", "label": "virtuoso 1.3.1"}
        result["candidate_meta"] = {"request_list": "bbbb", "target": "http://store/sparql"}
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            compare_results.print_report(argparse.Namespace(baseline="a.jsonl", candidate="b.jsonl",
                                                             examples=0, preview=0), result)
        self.assertIn("a.jsonl (0 requests; virtuoso 1.3.1)", output.getvalue())
        self.assertIn("not replayed from the same request list", output.getvalue())


class Timelines(unittest.TestCase):
    def test_replay_timeline(self):
        def record(seq, kind, seconds, error_class=None):
            return {"seq": seq, "kind": kind, "duration": seconds, "error_class": error_class,
                    "replayed_at": "2026-12-09T12:00:%02d.000Z" % seq}
        records = [record(1, "select", 0.001), record(2, "select", 0.003), record(3, "update", 0.002),
                   record(4, "select", 0.010), record(5, "select", 0.5, "timeout"), record(6, "select", 0.020)]
        rows = replay_sparql.timeline(records, 2)
        self.assertEqual([(row["first"], row["last"], row["reads"], row["updates"], row["failed"]) for row in rows],
                         [(1, 3, 2, 1, 0), (4, 6, 3, 0, 1)])
        self.assertEqual([row["read_median"] for row in rows], [0.001, 0.010])  # the timed-out read is left out
        self.assertEqual(rows[1]["started"], "2026-12-09T12:00:04.000Z")
        self.assertEqual(replay_sparql.timeline(records, 0), [])
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            replay_sparql.print_timeline(records, 2)
        self.assertIn("4-6", output.getvalue())
        self.assertIn("12:00:04", output.getvalue())

    def test_compare_timeline(self):
        sequence = [(False, compare_results.IDENTICAL, 1.0, 2.0), (False, compare_results.NOTATION, 3.0, 9.0),
                    (True, compare_results.UPDATE_OK, 1.0, 1.0), (False, compare_results.DIFFERENT, 1.0, 1.0),
                    (False, compare_results.IDENTICAL, 4.0, 4.0)]
        rows = compare_results.timeline_rows(sequence, 2)
        self.assertEqual([(row["first"], row["last"], row["updates"], row["comparable_reads"], row["other_reads"])
                          for row in rows], [(1, 3, 1, 2, 0), (4, 5, 0, 1, 1)])
        self.assertEqual((rows[0]["baseline_median_ms"], rows[0]["candidate_median_ms"]), (1.0, 2.0))
        self.assertEqual((rows[1]["baseline_median_ms"], rows[1]["candidate_median_ms"]), (4.0, 4.0))
        self.assertEqual(compare_results.timeline_rows([], 5), [])


G1, G2 = "<http://g/1>", "<http://g/2>"


class ScopeEncoding(unittest.TestCase):
    def rewritten(self, query, encoding="filter"):
        text, note = scope.rewrite_scope(query, encoding)
        self.assertEqual(note, "rewritten")
        return text

    def test_filter_encoding(self):
        query = ("PREFIX ex: <http://ex/> SELECT ?s ?o FROM <http://g/1> FROM <http://g/2> WHERE "
                 "{ ?s a ex:T ; ex:p ?o , ?o2 . FILTER(?o > 1) OPTIONAL { ?s ex:q ?q } } ORDER BY ?s LIMIT 3")
        allowed = "(<http://g/1>, <http://g/2>)"
        self.assertEqual(self.rewritten(query), (
            "PREFIX ex: <http://ex/> SELECT ?s ?o WHERE "
            "{ VALUES ?__g1 { <http://g/1> <http://g/2> } GRAPH ?__g1 { ?s a ex:T . }"
            " GRAPH ?__g2 { ?s ex:p ?o . } FILTER(?__g2 IN " + allowed + ")"
            " GRAPH ?__g3 { ?s ex:p ?o2 . } FILTER(?__g3 IN " + allowed + ")"
            " FILTER (?o > 1)"
            " OPTIONAL { GRAPH ?__g4 { ?s ex:q ?q . } FILTER(?__g4 IN " + allowed + ") } }"
            " ORDER BY ?s LIMIT 3"))

    def test_filter_encoding_looks_up_per_graph_what_starts_from_nothing(self):
        def forms(where):
            text = self.rewritten("SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE " + where)
            return "".join("V" if part.startswith("VALUES ?__g") else "F"
                           for part in re.findall(r"VALUES \?__g\d+ \{[^}]*\} GRAPH|GRAPH \?__g", text))

        # V: the graph comes from VALUES; F: any graph, filtered afterwards
        self.assertEqual(forms("{ ?s a ex:T ; ex:p ?o . ?o ex:q ?v }"), "VFF")
        # groups that join the rows of the patterns before them
        self.assertEqual(forms("{ ?s a ex:T OPTIONAL { ?s ex:p ?o . ?o ex:q ?v } }"), "VFF")
        self.assertEqual(forms("{ ?s a ex:T FILTER NOT EXISTS { ?s ex:p ?o } }"), "VF")
        self.assertEqual(forms("{ FILTER EXISTS { ?s ex:p ?o } ?s a ex:T }"), "FV")
        self.assertEqual(forms("{ ?s a ex:T BIND(EXISTS { ?s ex:p ?o } AS ?has) }"), "VF")
        self.assertEqual(forms("{ ?s a ex:T { ?s ex:p ?o } UNION { ?s ex:q ?o } }"), "VFF")
        self.assertEqual(forms("{ ?s a ex:T { { ?s ex:p ?o } } }"), "VF")
        # parts that are evaluated on their own
        self.assertEqual(forms("{ ?s a ex:T MINUS { ?s ex:p ?o . ?o ex:q ?v } }"), "VVF")
        self.assertEqual(forms("{ ?s a ex:T { SELECT ?s WHERE { ?s ex:p ?o ; ex:q ?v } LIMIT 3 } }"), "VVF")
        self.assertEqual(forms("{ ?s a ex:T OPTIONAL { SELECT ?s WHERE { ?s ex:p ?o } LIMIT 3 } }"), "VV")
        self.assertEqual(forms("{ ?s a ex:T FILTER NOT EXISTS { SELECT ?s WHERE { ?s ex:p ?o } LIMIT 3 } }"), "VV")
        # a group that stands first in its group; what follows it joins its rows
        self.assertEqual(forms("{ { ?s a ex:T } UNION { ?s a ex:U ; ex:p ?o } ?s ex:q ?v }"), "VVFF")
        self.assertEqual(forms("{ { SELECT ?s WHERE { ?s ex:p ?o } LIMIT 3 } ?s ex:q ?v }"), "VF")
        self.assertEqual(forms("{ { { ?s a ex:T } } ?s ex:q ?v }"), "VF")
        self.assertEqual(forms("{ OPTIONAL { ?s ex:p ?o } ?s a ex:T }"), "VV")
        self.assertEqual(forms("{ ?s a ex:T MINUS { { ?s ex:p ?o } UNION { ?s ex:q ?o } ?s ex:r ?v } }"), "VVVF")
        # VALUES, BIND and FILTER produce no rows to look a pattern up with
        self.assertEqual(forms("{ VALUES ?t { ex:T ex:U } BIND(1 AS ?one) FILTER(?one = 1) ?s a ?t ; ex:p ?o }"), "VF")

    def test_union_encoding(self):
        self.assertEqual(self.rewritten("ASK FROM <http://g/1> FROM <http://g/2> { ?s ?p ?o }", "union"),
                         "ASK { { GRAPH <http://g/1> { ?s ?p ?o . } } UNION { GRAPH <http://g/2> { ?s ?p ?o . } } }")
        self.assertEqual(self.rewritten("ASK FROM <http://g/1> { ?s ?p ?o }", "union"),
                         "ASK { GRAPH <http://g/1> { ?s ?p ?o . } }")

    def test_paths_become_single_triples(self):
        self.assertEqual(self.rewritten("SELECT ?o FROM <http://g/1> WHERE { ?s ex:a/^ex:b/ex:c ?o }", "union"),
                         "SELECT ?o WHERE { GRAPH <http://g/1> { ?s ex:a ?__p1 . } GRAPH <http://g/1> { ?__p2 ex:b ?__p1 . }"
                         " GRAPH <http://g/1> { ?__p2 ex:c ?o . } }")

    def test_every_construct_keeps_its_place(self):
        query = ('SELECT ?uuid (COUNT(?x) AS ?n) FROM <http://g/1> WHERE { ?m a ex:M ; ex:uuid ?uuid . '
                 'VALUES ?c { ex:a ex:b } { ?m ex:r ?c } UNION { ?m ex:s ?c } MINUS { ?m ex:gone true } '
                 'FILTER NOT EXISTS { ?m ex:hidden "yes"@en } '
                 'FILTER(?uuid != "x" && NOT EXISTS { ?m ex:t "1"^^ex:int }) BIND(STR(?c) AS ?label) '
                 '{ SELECT ?m WHERE { ?m ex:start ?d } ORDER BY ?d LIMIT 5 } } GROUP BY ?uuid')
        text = self.rewritten(query)
        self.assertNotIn("FROM", text)
        self.assertEqual(text.count("GRAPH ?__g"), 8)
        for part in ("SELECT ?uuid (COUNT(?x) AS ?n) WHERE { VALUES ?__g1 { <http://g/1> } GRAPH ?__g1 { ?m a ex:M . }",
                     "VALUES ?c { ex:a ex:b }", "} UNION {",
                     "MINUS { VALUES ?__g5 { <http://g/1> } GRAPH ?__g5 { ?m ex:gone true . } }",
                     'FILTER NOT EXISTS { GRAPH ?__g6 { ?m ex:hidden "yes"@en . }',
                     '&& NOT EXISTS { GRAPH ?__g7 { ?m ex:t "1"^^ex:int . }', "BIND(STR(?c) AS ?label)",
                     "{ SELECT ?m WHERE { VALUES ?__g8 { <http://g/1> } GRAPH ?__g8 { ?m ex:start ?d . } }",
                     "ORDER BY ?d LIMIT 5 }"):
            self.assertIn(part, text)
        self.assertTrue(text.endswith("} GROUP BY ?uuid"))
        # one graph: the union encoding writes plain GRAPH blocks, around every pattern as well
        self.assertEqual(self.rewritten(query, "union").count("GRAPH <http://g/1>"), 8)
        # more graphs: it leaves MINUS and EXISTS alone; the rest is rewritten the same way
        query = query.replace("FROM <http://g/1>", "FROM <http://g/1> FROM <http://g/2>")
        self.assertEqual(scope.rewrite_scope(query, "union"), (None, "unsupported: MINUS in the union encoding"))
        plain = query.replace("MINUS { ?m ex:gone true } ", "").replace('FILTER NOT EXISTS { ?m ex:hidden "yes"@en } ', "")
        plain = plain.replace(' && NOT EXISTS { ?m ex:t "1"^^ex:int }', "")
        self.assertNotIn("EXISTS", plain)
        self.assertEqual(self.rewritten(plain, "union").count("GRAPH <http://g/1>"), 5)

    def test_union_encoding_leaves_out_what_virtuoso_answers_wrongly(self):
        scoped = "SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { ?s a ex:T . %s }"
        for inner, construct in (("OPTIONAL { ?s ex:p ?o }", "OPTIONAL"), ("MINUS { ?s ex:p ?o }", "MINUS"),
                                 ("FILTER EXISTS { ?s ex:p ?o }", "EXISTS"), ("FILTER NOT EXISTS { ?s ex:p ?o }", "EXISTS"),
                                 ("FILTER(?s != ex:a && EXISTS { ?s ex:p ?o })", "EXISTS"),
                                 ("BIND(EXISTS { ?s ex:p ?o } AS ?has)", "EXISTS"),
                                 ("{ ?s ex:q ?o } UNION { ?s ex:r ?o OPTIONAL { ?s ex:p ?o } }", "OPTIONAL")):
            self.assertEqual(scope.rewrite_scope(scoped % inner, "union"),
                             (None, "unsupported: %s in the union encoding" % construct), inner)
            self.assertEqual(scope.rewrite_scope(scoped % inner, "filter")[1], "rewritten", inner)
        # with one graph no UNION is written, and Virtuoso answers these correctly
        single = ("SELECT ?s FROM <http://g/1> WHERE { ?s a ex:T . OPTIONAL { ?s ex:p ?o } "
                  "FILTER NOT EXISTS { ?s ex:q ?o } MINUS { ?s ex:r ?o } }")
        self.assertEqual(self.rewritten(single, "union"),
                         "SELECT ?s WHERE { GRAPH <http://g/1> { ?s a ex:T . } OPTIONAL { GRAPH <http://g/1> { ?s ex:p ?o . } } "
                         "FILTER NOT EXISTS { GRAPH <http://g/1> { ?s ex:q ?o . } } MINUS { GRAPH <http://g/1> { ?s ex:r ?o . } } }")

    def test_exists_outside_the_where_group_is_left_alone(self):
        # its group would keep its bare patterns and lose the scope with the FROM list
        cases = [("SELECT ?m (EXISTS { ?x ex:holds ?m } AS ?held) FROM <http://g/1> WHERE { ?m a ex:M }", "in a SELECT clause"),
                 ("SELECT ?m FROM <http://g/1> WHERE { ?m a ex:M } GROUP BY ?m HAVING (EXISTS { ?x ex:holds ?m })",
                  "after the WHERE group"),
                 ("SELECT ?m FROM <http://g/1> WHERE { ?m a ex:M } ORDER BY DESC(NOT EXISTS { ?x ex:holds ?m }) LIMIT 3",
                  "after the WHERE group"),
                 ("SELECT ?m FROM <http://g/1> WHERE { { SELECT ?m (exists { ?x ex:holds ?m } AS ?held) WHERE { ?m a ex:M } } }",
                  "in a SELECT clause"),
                 ("SELECT ?m FROM <http://g/1> WHERE { { SELECT ?m WHERE { ?m a ex:M } GROUP BY ?m "
                  "HAVING (EXISTS { ?x ex:holds ?m }) } }", "braces in the solution modifiers")]
        for query, reason in cases:
            for encoding in scope.ENCODINGS:
                text, note = scope.rewrite_scope(query, encoding)
                self.assertIsNone(text, query)
                self.assertIn(reason, note, query)
        # only the keyword: a variable, a prefixed name or a string with that name is something else
        named = 'SELECT ?exists FROM <http://g/1> WHERE { ?exists ex:exists "exists" } ORDER BY ?exists'
        self.assertEqual(scope.rewrite_scope(named, "filter")[1], "rewritten")
        # a read without a FROM list has no scope to rewrite, whatever else it holds
        for query in ("SELECT ?m (EXISTS { ?x ex:holds ?m } AS ?held) WHERE { ?m a ex:M }", "SELECT * WHERE { ?s ?p ?o }"):
            self.assertEqual(scope.rewrite_scope(query, "filter"), (None, "no FROM list"), query)

    def test_count_distinct_star_is_left_alone(self):
        # it counts over every variable in scope, and the rewrite adds variables
        path = "SELECT (COUNT(DISTINCT *) AS ?n) FROM <http://g/1> FROM <http://g/2> WHERE { ?s ex:a/ex:b ?o }"
        plain = ("SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { ?s ex:a ?o } GROUP BY ?s HAVING (COUNT(DISTINCT *) > 1)",
                 "SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { { SELECT ?s WHERE { ?s ex:a ?o } GROUP BY ?s "
                 "HAVING (count(distinct *) > 1) } }")
        for query in (path, *plain):
            self.assertEqual(scope.rewrite_scope(query, "filter"), (None, "unsupported: COUNT(DISTINCT *)"), query)
        self.assertEqual(scope.rewrite_scope(path, "union"), (None, "unsupported: COUNT(DISTINCT *)"))
        for query in plain:  # the union encoding adds a variable for a sequence path only
            self.assertEqual(scope.rewrite_scope(query, "union")[1], "rewritten", query)
        counted = "SELECT (COUNT(*) AS ?n) (SUM(?a * 2) AS ?b) (COUNT(DISTINCT ?s) AS ?c) FROM <http://g/1> WHERE { ?s ex:a ?a }"
        self.assertEqual(scope.rewrite_scope(counted, "filter")[1], "rewritten")
        self.assertEqual(scope.rewrite_scope("SELECT DISTINCT * FROM <http://g/1> WHERE { ?s ?p ?o }", "filter")[1],
                         "unsupported: SELECT *")
        self.assertEqual(scope.rewrite_scope("SELECT (COUNT(DISTINCT *) AS ?n) WHERE { ?s ?p ?o }", "filter")[1], "no FROM list")

    def test_a_graph_named_twice_counts_once(self):
        query = "ASK FROM <http://g/1> FROM <http://g/2> FROM <http://g/1> { ?s ?p ?o }"
        self.assertEqual(self.rewritten(query, "union"),
                         "ASK { { GRAPH <http://g/1> { ?s ?p ?o . } } UNION { GRAPH <http://g/2> { ?s ?p ?o . } } }")
        self.assertEqual(self.rewritten(query), "ASK { VALUES ?__g1 { <http://g/1> <http://g/2> } GRAPH ?__g1 { ?s ?p ?o . } }")

    def test_subqueries_wherever_a_group_can_stand(self):
        inner = "{ SELECT ?s (COUNT(?x) AS ?n) WHERE { ?s ex:p ?x } GROUP BY ?s }"
        self.assertEqual(self.rewritten("SELECT ?s ?n FROM <http://g/1> WHERE " + inner),
                         "SELECT ?s ?n WHERE { SELECT ?s (COUNT(?x) AS ?n) WHERE "
                         "{ VALUES ?__g1 { <http://g/1> } GRAPH ?__g1 { ?s ex:p ?x . } } GROUP BY ?s }")
        for keyword in ("OPTIONAL", "MINUS", "FILTER NOT EXISTS"):
            text = self.rewritten("SELECT ?s FROM <http://g/1> WHERE { ?s a ex:T %s %s }" % (keyword, inner))
            self.assertIn(keyword + " { SELECT ?s (COUNT(?x) AS ?n) WHERE { VALUES ?__g2 { <http://g/1> } "
                          "GRAPH ?__g2 { ?s ex:p ?x . } }", text)
            self.assertTrue(text.endswith("} GROUP BY ?s } }"), text)
        # a subquery may end in a VALUES block
        text = self.rewritten("SELECT ?s FROM <http://g/1> WHERE { { SELECT ?s WHERE { ?s ex:p ?x } "
                              "ORDER BY ?s LIMIT 5 VALUES ?x { ex:a ex:b } } }", "union")
        self.assertEqual(text, "SELECT ?s WHERE { { SELECT ?s WHERE { GRAPH <http://g/1> { ?s ex:p ?x . } } "
                               "ORDER BY ?s LIMIT 5 VALUES ?x { ex:a ex:b } } }")

    def test_construct_and_other_text(self):
        text = self.rewritten('CONSTRUCT { ?s ?p ?o } FROM <http://g/1> WHERE { ?s ex:uuid "u" . ?s ?p ?o . }')
        self.assertTrue(text.startswith("CONSTRUCT { ?s ?p ?o } WHERE { VALUES ?__g1"))
        text = self.rewritten('SELECT ?s FROM <http://g/1> WHERE { ?s ex:label "a { FROM <x> } b" . # FILTER\n ?s ex:other ?o }')
        self.assertIn('?s ex:label "a { FROM <x> } b" .', text)
        self.assertEqual(text.count("GRAPH ?__g"), 2)
        text = self.rewritten("SELECT ?__g1 FROM <http://g/1> WHERE { ?__g1 ?p ?o }")
        self.assertIn("VALUES ?__g2 { <http://g/1> } GRAPH ?__g2 { ?__g1 ?p ?o . }", text)

    def test_padding_the_scope(self):
        padded = " FROM <http://padding.invalid/graph/1> FROM <http://padding.invalid/graph/2>"
        self.assertEqual(scope.pad_scope("SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { ?s ?p ?o }", 2),
                         ("SELECT ?s FROM <http://g/1> FROM <http://g/2>" + padded + " WHERE { ?s ?p ?o }", "padded"))
        self.assertEqual(scope.pad_scope("CONSTRUCT { ?s ?p ?o } FROM <http://g/1> WHERE { ?s ?p ?o }", 2)[0],
                         "CONSTRUCT { ?s ?p ?o } FROM <http://g/1>" + padded + " WHERE { ?s ?p ?o }")
        self.assertEqual(scope.pad_scope("DESCRIBE <http://ex/a> FROM <http://g/1>", 1)[0],
                         "DESCRIBE <http://ex/a> FROM <http://g/1> FROM <http://padding.invalid/graph/1>")
        self.assertEqual(scope.pad_scope('SELECT ?s WHERE { ?s ?p "FROM <http://x>" }', 3), (None, "no FROM list"))
        self.assertEqual(scope.pad_scope("SELECT ?s WHERE { { SELECT ?s WHERE { ?s ?p ?o } } }", 3), (None, "no FROM list"))
        # the padding graphs take part in a rewritten scope as well
        text = self.rewritten(scope.pad_scope("ASK FROM <http://g/1> { ?s ?p ?o }", 1)[0], "union")
        self.assertEqual(text, "ASK { { GRAPH <http://g/1> { ?s ?p ?o . } } UNION "
                               "{ GRAPH <http://padding.invalid/graph/1> { ?s ?p ?o . } } }")

    def test_padding_with_graphs_from_a_file(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "graphs.txt")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write("# IRIs the store knows; none of them names a graph\n<http://ex/p1>\nhttp://g/1\n\n"
                             "http://ex/ns#p2\n<http://ex/p1>\nhttp://ex/p3\n")
            graphs = scope.read_padding_graphs(path)
            self.assertEqual(graphs, ["<http://ex/p1>", "<http://g/1>", "<http://ex/ns#p2>", "<http://ex/p3>"])
            # a graph the query names already is passed over, so that no graph is listed twice
            self.assertEqual(scope.pad_scope("ASK FROM <http://g/1> { ?s ?p ?o }", 2, graphs)[0],
                             "ASK FROM <http://g/1> FROM <http://ex/p1> FROM <http://ex/ns#p2> { ?s ?p ?o }")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write("http://ex/p1\nnot an iri\n")
            with self.assertRaisesRegex(ValueError, "line 2 is not an IRI"):
                scope.read_padding_graphs(path)
            # fewer graphs are left than asked for: a shorter list would not compare, so the query stays as it is
            self.assertEqual(scope.pad_scope("ASK FROM <http://g/1> FROM <http://ex/p1> { ?s ?p ?o }", 3, graphs[:3]),
                             (None, scope.TOO_FEW))
            # the header line of a saved query result is no IRI; a byte order mark is not part of one
            for header in ("s", "?s", '"s"'):
                with open(path, "w", encoding="utf-8") as handle:
                    handle.write(header + "\nhttp://ex/p1\n")
                with self.assertRaisesRegex(ValueError, "line 1 is not an IRI"):
                    scope.read_padding_graphs(path)
            with open(path, "w", encoding="utf-8-sig") as handle:
                handle.write("http://ex/p1\n<http://ex/p2>\n")
            self.assertEqual(scope.read_padding_graphs(path), ["<http://ex/p1>", "<http://ex/p2>"])

    def test_what_is_left_alone(self):
        self.assertEqual(scope.rewrite_scope("SELECT ?s WHERE { ?s ?p ?o }", "filter"), (None, "no FROM list"))
        cases = [
            ("SELECT * FROM <http://g/1> WHERE { ?s ?p ?o }", "SELECT *"),
            ("SELECT ?s FROM <http://g/1> WHERE { GRAPH ?g { ?s ?p ?o } }", "GRAPH pattern"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ex:p* ?o }", "property path"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ex:p|ex:q ?o }", "property path"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ex:p [ ex:q ?o ] }", "blank node"),
            ("SELECT ?s FROM <http://g/1> WHERE { _:b ex:p ?s }", "blank node"),
            ("SELECT ?s FROM <http://g/1> FROM NAMED <http://g/2> WHERE { ?s ?p ?o }", "FROM NAMED"),
            ("SELECT ?s FROM <http://g/1> WHERE { { SELECT * WHERE { ?s ?p ?o } } }", "SELECT * in a subquery"),
            ("DESCRIBE <http://ex/a> FROM <http://g/1>", "not a SELECT"),
            ("CONSTRUCT FROM <http://g/1> WHERE { ?s ?p ?o }", "CONSTRUCT WHERE"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o ", "unexpected end"),
        ]
        for query, reason in cases:
            text, note = scope.rewrite_scope(query, "filter")
            self.assertIsNone(text, query)
            self.assertTrue(note.startswith("unsupported: "), note)
            self.assertIn(reason, note, query)

    def test_replay_sends_the_rewritten_query(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), FakeServices)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        requests = [{"_id": "scoped", "sparql": "SELECT ?s FROM <http://g/1> WHERE { ?s a <http://ex/T> }"},
                    {"_id": "sudo", "sparql": "SELECT ?s WHERE { ?s a <http://ex/T> }"},
                    {"_id": "star", "sparql": "SELECT * FROM <http://g/1> WHERE { ?s ?p ?o }"},
                    {"_id": "write", "sparql": "INSERT DATA { GRAPH <http://g/1> { <http://ex/s> a <http://ex/T> } }"}]
        listing = os.path.join(folder.name, "list.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(request) + "\n" for request in requests))
        results = os.path.join(folder.name, "results.jsonl")
        FakeServices.sparql_bodies.clear()
        output = io.StringIO()
        target = "http://127.0.0.1:%d/sparql" % server.server_address[1]
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                             "--results-file", results, "--scope-encoding", "filter"]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        sent = [body.get("query", body.get("update"))[0] for body in FakeServices.sparql_bodies[1:]]  # after the probe
        self.assertEqual(sent[0], "SELECT ?s WHERE { VALUES ?__g1 { <http://g/1> } GRAPH ?__g1 { ?s a <http://ex/T> . } }")
        self.assertEqual(sent[1:], [request["sparql"] for request in requests[1:]])
        records, meta = compare_results.load(results)
        self.assertEqual(meta["scope_encoding"], "filter")
        self.assertEqual([record["sparql"] for record in records.values()], [request["sparql"] for request in requests])
        self.assertEqual([record.get("scope") for record in records.values()],
                         ["rewritten", "no FROM list", "unsupported: SELECT *", None])
        self.assertIn("Scope encoding: filter (1 rewritten, 1 no FROM list, 1 unsupported: SELECT *)", output.getvalue())

        FakeServices.sparql_bodies.clear()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                             "--results-file", results, "--pad-scope", "2"]), \
                contextlib.redirect_stdout(io.StringIO()):
            replay_sparql.main()
        sent = [body.get("query", body.get("update"))[0] for body in FakeServices.sparql_bodies[1:]]
        self.assertEqual(sent[0], "SELECT ?s FROM <http://g/1> FROM <http://padding.invalid/graph/1> "
                                  "FROM <http://padding.invalid/graph/2> WHERE { ?s a <http://ex/T> }")
        self.assertEqual(sent[1], requests[1]["sparql"])  # no FROM list: nothing to pad
        self.assertEqual(sent[3], requests[3]["sparql"])  # updates are never padded
        records, meta = compare_results.load(results)
        self.assertEqual(meta["pad_scope"], 2)
        self.assertEqual(records["scoped"]["sparql"], requests[0]["sparql"])
        self.assertEqual([record.get("padded") for record in records.values()], [True, None, True, None])

        # graphs to pad with from a file, another encoding, and no answer check
        graphs = os.path.join(folder.name, "graphs.txt")
        with open(graphs, "w", encoding="utf-8") as handle:
            handle.write("http://ex/known-1\nhttp://ex/known-2\n")
        FakeServices.sparql_bodies.clear()
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                             "--results-file", results, "--pad-scope", "1", "--pad-graphs", graphs,
                                             "--scope-encoding", "union", "--no-answer-check"]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        sent = [body.get("query", body.get("update"))[0] for body in FakeServices.sparql_bodies[1:]]
        self.assertEqual(sent[0], "SELECT ?s WHERE { { GRAPH <http://g/1> { ?s a <http://ex/T> . } } UNION "
                                  "{ GRAPH <http://ex/known-1> { ?s a <http://ex/T> . } } }")
        self.assertEqual(sent[2], "SELECT * FROM <http://g/1> FROM <http://ex/known-1> WHERE { ?s ?p ?o }")
        records, meta = compare_results.load(results)
        self.assertEqual((meta["pad_scope"], meta["pad_graphs"], meta["answer_check"]), (1, graphs, False))
        self.assertEqual([(record.get("padded"), record.get("scope")) for record in records.values()],
                         [(True, "rewritten"), (None, "no FROM list"), (True, "unsupported: SELECT *"), (None, None)])
        self.assertIn("Scope padding : the first 1 graphs of %s added to the FROM list of 2 reads "
                      "(1 reads have no FROM list)" % graphs, output.getvalue())
        self.assertIn("Scope rewrite : ", output.getvalue())
        self.assertNotIn("Answer check", output.getvalue())

        for arguments, message in ((["--pad-graphs", graphs], "needs --pad-scope"),
                                   (["--pad-graphs", graphs, "--pad-scope", "3"], "lists 2 graphs")):
            with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                                 *arguments]), self.assertRaises(SystemExit) as stopped:
                replay_sparql.main()
            self.assertIn(message, str(stopped.exception))


class QuietServer(http.server.ThreadingHTTPServer):
    """A test server that does not print the error when a client has gone away
    before its answer was written, as stopped replays do."""
    daemon_threads = True

    def handle_error(self, request, client_address):
        pass


def child_processes(parent):
    """The processes whose parent is ``parent`` and that have not ended."""
    found = []
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            try:
                with open("/proc/%s/stat" % entry) as handle:
                    state, parent_id = handle.read().rsplit(")", 1)[1].split()[:2]
            except OSError:
                continue  # ended while we looked
            if int(parent_id) == parent and state != "Z":
                found.append(int(entry))
    return found


def process_running(process_id):
    try:
        with open("/proc/%d/stat" % process_id) as handle:
            return handle.read().rsplit(")", 1)[1].split()[0] != "Z"
    except OSError:
        return False


_real_worker_start = replay_sparql._worker_start


def start_a_worker_that_fails(settings):
    """Starts a worker process as replay_sparql does, but its answer check
    raises for an answer that holds the word boom."""
    _real_worker_start(settings)
    check = answers.answer_signature

    def failing(form, status, content_type, body, **options):
        if b"boom" in (body or b""):
            raise RuntimeError("planted failure in a worker")
        return check(form, status, content_type, body, **options)
    answers.answer_signature = failing


class SlowStore(http.server.BaseHTTPRequestHandler):
    """A SPARQL endpoint that takes 40 ms per request (200 ms when the text says
    slow, 5 s when it says sleepy), notes when each request came in and when its
    answer was ready, and answers with one row that holds the text it was sent,
    or with HTTP 400 when the text says refused."""
    log = []
    arrived = []  # the texts, as they come in
    lock = threading.Lock()

    def log_message(self, *args):
        pass

    def do_POST(self):
        fields = urllib.parse.parse_qs(self.rfile.read(int(self.headers.get("Content-Length", 0))).decode())
        text = fields.get("query", fields.get("update"))[0]
        started = time.monotonic()
        with self.lock:
            type(self).arrived.append(text)
        time.sleep(5.0 if "sleepy" in text else 0.2 if "slow" in text else 0.04)
        with self.lock:
            type(self).log.append((text, started, time.monotonic()))
        body = select([{"x": lit(text)}])
        self.send_response(400 if "refused" in text else 200)
        self.send_header("Content-Type", JSON)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class Concurrency(unittest.TestCase):
    """One list, replayed one request at a time and four at a time."""

    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        server = QuietServer(("127.0.0.1", 0), SlowStore)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        cls.addClassCleanup(server.server_close)
        cls.addClassCleanup(server.shutdown)
        cls.target = "http://127.0.0.1:%d/sparql" % server.server_address[1]

        def read(number, predicate="p"):
            return {"_id": "r%02d" % number, "event_start": "2026-10-14T11:52:%02d.000Z" % number,
                    "sparql": "SELECT ?s FROM <http://g/1> WHERE { ?s <http://ex/%s> %d }" % (predicate, number)}
        # reads 1 to 6, an update, reads 7 to 12, a request of an unknown kind, reads 13 to 15
        cls.requests = ([read(1, "slow")] + [read(number) for number in range(2, 7)]
                        + [{"_id": "write", "sparql": "INSERT DATA { GRAPH <http://g/1> { <http://ex/s> <http://ex/p> 1 } }"}]
                        + [read(number) for number in range(7, 13)]
                        + [{"_id": "unknown", "sparql": "FROBNICATE <http://g/1>"}]
                        + [read(number) for number in range(13, 16)])
        cls.listing = os.path.join(cls.folder.name, "list.jsonl")
        with open(cls.listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(request) + "\n" for request in cls.requests))
        graphs = os.path.join(cls.folder.name, "graphs.txt")
        with open(graphs, "w", encoding="utf-8") as handle:
            handle.write("http://ex/known-1\nhttp://ex/known-2\n")
        cls.files, cls.outputs, cls.logs = {}, {}, {}
        for workers in (1, 4):
            cls.files[workers] = os.path.join(cls.folder.name, "results.%d.jsonl" % workers)
            SlowStore.log.clear()
            cls.outputs[workers] = cls.run_tool(
                "--queries-file", cls.listing, "--target", cls.target, "--results-file", cls.files[workers],
                "--concurrency", str(workers), "--scope-encoding", "filter", "--pad-scope", "1",
                "--pad-graphs", graphs, "--label", "%d at a time" % workers)
            cls.logs[workers] = SlowStore.log[1:]  # after the probe

    @staticmethod
    def run_tool(*arguments):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", *arguments]), contextlib.redirect_stdout(output):
            replay_sparql.main()
        return output.getvalue()

    def test_reads_overlap_and_other_requests_run_alone(self):
        def most_in_flight(log):
            return max(sum(1 for _, started, ready in log if started <= moment < ready) for _, moment, _ in log)

        log = self.logs[4]
        self.assertEqual(len(log), len(self.requests))
        self.assertEqual(most_in_flight(self.logs[1]), 1)
        self.assertLessEqual(most_in_flight(log), 4)
        self.assertGreaterEqual(most_in_flight(log), 3)
        (_, write_started, write_ready), = [entry for entry in log if entry[0].startswith("INSERT DATA")]
        (_, unknown_started, unknown_ready), = [entry for entry in log if entry[0].startswith("FROBNICATE")]
        reads = 0
        for text, started, ready in log:
            if text.startswith("SELECT"):
                reads += 1
                number = int(re.search(r"<http://ex/(?:p|slow)> (\d+)", text).group(1))
                if number <= 6:  # before the update in the list: answered before the update was sent
                    self.assertLessEqual(ready, write_started, text)
                elif number <= 12:
                    self.assertGreaterEqual(started, write_ready, text)
                    self.assertLessEqual(ready, unknown_started, text)
                else:
                    self.assertGreaterEqual(started, unknown_ready, text)
        self.assertEqual(reads, 15)

    def test_records_are_those_of_a_sequential_replay_in_list_order(self):
        one, one_meta = compare_results.load(self.files[1])
        four, meta = compare_results.load(self.files[4])
        self.assertEqual(meta["concurrency"], 4)
        self.assertEqual(list(four), [request["_id"] for request in self.requests])  # the slow first read included
        self.assertEqual([record["seq"] for record in four.values()], list(range(1, len(self.requests) + 1)))
        for key, record in four.items():
            self.assertEqual(list(record), list(one[key]), key)  # the same fields in the same order
            for field in record:
                if field not in ("replayed_at", "duration_ms"):
                    self.assertEqual(record[field], one[key][field], (key, field))
        self.assertEqual(four["r02"]["sparql"], self.requests[1]["sparql"])
        self.assertEqual((four["r02"]["scope"], four["r02"]["padded"], four["r02"]["rows"]), ("rewritten", True, 1))
        # the store answers with the text it was sent, so equal answers mean the workers sent the same texts
        result = compare_results.compare(one, four, one_meta, meta)
        self.assertEqual(result["reads"], {compare_results.IDENTICAL: 16})  # the unknown kind counts as a read
        # but it ran alone with four at a time, so it is not timed with the reads that overlapped
        self.assertEqual((result["timing"]["reads"], result["untimed_alone"]), (15, 1))
        self.assertEqual(compare_results.compare(four, four, meta, meta)["timing"]["reads"], 16)

    def test_report_gives_throughput_and_requests_in_flight(self):
        output = self.outputs[4]
        self.assertIn("Queries       : 17 replayed with up to 4 at a time (in file order; "
                      "2 requests that are not reads ran alone)", output)
        wall, rate, flying = (float(re.search(pattern, output).group(1)) for pattern in (
            r"Wall time     : ([\d.]+) s", r"Throughput    : ([\d.]+) requests/s", r"In flight     : ([\d.]+) requests"))
        self.assertAlmostEqual(rate, 17 / wall, delta=17 / wall * 0.2)  # both are rounded to one decimal
        self.assertGreater(flying, 1.2)
        self.assertLessEqual(flying, 4)
        self.assertIn("Answer check  : 0.0 s (added up over the workers, which spend it between their requests, "
                      "within the wall time)", output)
        self.assertIn("Queries       : 17 replayed sequentially (in file order)", self.outputs[1])
        self.assertNotIn("Throughput", self.outputs[1])
        self.assertNotIn("In flight", self.outputs[1])

    def test_comparison_names_the_number_of_requests_at_a_time(self):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["compare_results.py", self.files[1], self.files[4]]), \
                contextlib.redirect_stdout(output):
            compare_results.main()
        report = output.getvalue()
        self.assertIn("scope padded with 1 graphs from %s, up to 4 requests at a time, "
                      % os.path.join(self.folder.name, "graphs.txt"), report)
        self.assertNotIn("up to 1 requests", report)
        flying = float(re.search(r"up to 4 requests at a time, ([\d.]+) in flight on average", report).group(1))
        self.assertGreater(flying, 1.2)
        self.assertLessEqual(flying, 4)
        self.assertIn("Note      : the two replays ran with a different number of requests at a time (1 and 4).", report)
        self.assertIn("Note      : 1 request of an unknown kind is left out of the timing tables", report)
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["compare_results.py", self.files[4], self.files[4]]), \
                contextlib.redirect_stdout(output):
            compare_results.main()
        self.assertNotIn("different number of requests", output.getvalue())

    def test_a_worker_that_stops_ends_the_replay(self):
        start_workers = replay_sparql.start_workers

        def start_and_lose_one(settings, count):
            pool = start_workers(settings, count)
            next(iter(pool._processes.values())).kill()
            return pool
        results = os.path.join(self.folder.name, "stopped.jsonl")
        with mock.patch.object(replay_sparql, "start_workers", start_and_lose_one), \
                self.assertRaises(SystemExit) as stopped:
            self.run_tool("--queries-file", self.listing, "--target", self.target, "--results-file", results,
                          "--concurrency", "2")
        self.assertIn("A worker process stopped unexpectedly", str(stopped.exception))
        with open(results, encoding="utf-8") as handle:
            self.assertIn("_meta", json.loads(handle.readline()))  # the file was closed with what there was

    @unittest.skipUnless(os.path.isdir("/proc/self"), "needs /proc to find the worker processes")
    def test_workers_end_when_the_replay_is_killed(self):
        children, running = child_processes, process_running
        listing = os.path.join(self.folder.name, "long.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            for number in range(60):  # 200 ms each: the replay is still busy when it is killed
                handle.write(json.dumps({"_id": "s%02d" % number,
                                         "sparql": "SELECT ?s WHERE { ?s <http://ex/slow> %d }" % number}) + "\n")
        replay = subprocess.Popen(
            [sys.executable, replay_sparql.__file__, "--queries-file", listing, "--target", self.target,
             "--concurrency", "2"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 20
            workers = []
            while len(workers) < 3 and time.monotonic() < deadline:  # two workers and multiprocessing's tracker
                time.sleep(0.05)
                workers = children(replay.pid)
            self.assertGreaterEqual(len(workers), 3)
            time.sleep(0.5)  # let them start on their requests
            replay.kill()    # nothing in the replay gets to run after this
            replay.wait()
            deadline = time.monotonic() + 10
            while any(running(worker) for worker in workers) and time.monotonic() < deadline:
                time.sleep(0.05)
            left = [worker for worker in workers if running(worker)]
            for worker in left:
                os.kill(worker, signal.SIGKILL)
            self.assertEqual(left, [])
        finally:
            if replay.poll() is None:
                replay.kill()
                replay.wait()

    @unittest.skipUnless(os.path.isdir("/proc/self"), "needs /proc to find the worker processes")
    def test_a_stopped_replay_keeps_what_was_answered_and_leaves_no_worker(self):
        # The first read takes 5 s. The 20 after it are answered meanwhile, and
        # wait for it before they can be written in list order.
        listing = os.path.join(self.folder.name, "stopped-list.jsonl")
        results = os.path.join(self.folder.name, "stopped-results.jsonl")
        reads = [{"_id": "q00", "sparql": "SELECT ?s WHERE { ?s <http://ex/sleepy-stop> 0 }"}] + [
            {"_id": "q%02d" % number, "sparql": "SELECT ?s WHERE { ?s <http://ex/stop-test> %d }" % number}
            for number in range(1, 21)]
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(read) + "\n" for read in reads))
        replay = subprocess.Popen(
            [sys.executable, replay_sparql.__file__, "--queries-file", listing, "--target", self.target,
             "--concurrency", "3", "--results-file", results],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, start_new_session=True,
            # Ctrl-C as in a terminal, also when the tests run where SIGINT is ignored
            preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))
        try:
            deadline = time.monotonic() + 20
            while time.monotonic() < deadline and sum(
                    1 for text, *_ in list(SlowStore.log) if "stop-test" in text) < 20:
                time.sleep(0.02)
            time.sleep(0.3)  # the answers reach the replay
            workers = child_processes(replay.pid)
            self.assertGreaterEqual(len(workers), 3)
            os.killpg(replay.pid, signal.SIGINT)  # what Ctrl-C sends: the whole group
            stopped = time.monotonic()
            _, errors = replay.communicate(timeout=20)
            self.assertLess(time.monotonic() - stopped, 2.0)  # it does not wait for the 5 s read
            deadline = time.monotonic() + 5
            while any(process_running(worker) for worker in workers) and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertEqual([worker for worker in workers if process_running(worker)], [])
            self.assertNotIn("Process SpawnProcess", errors)  # the workers leave Ctrl-C to the replay
        finally:
            if replay.poll() is None:
                os.killpg(replay.pid, signal.SIGKILL)
                replay.wait()
        with open(results, encoding="utf-8") as handle:
            lines = [json.loads(line) for line in handle]
        self.assertIn("_meta", lines[0])
        records = lines[1:]
        # what was answered is kept, in list order, without the read that had no answer yet
        self.assertEqual([record["_id"] for record in records], ["q%02d" % number for number in range(1, 21)])
        for record in records:
            self.assertEqual(record["sparql"], reads[record["seq"] - 1]["sparql"])
            self.assertIsInstance(record["duration_ms"], float)
            self.assertEqual(record["rows"], 1)

    @unittest.skipUnless(os.path.isdir("/proc/self"), "needs /proc to find the worker processes")
    def test_a_second_interrupt_does_not_cut_the_clean_up_short(self):
        # timeout -s INT sends its signal to the replay and then once more to the replay's
        # process group; a second Ctrl-C does the same. Neither may lose the 20 answers
        # that wait for the slow first read.
        listing = os.path.join(self.folder.name, "twice-list.jsonl")
        results = os.path.join(self.folder.name, "twice-results.jsonl")
        reads = [{"_id": "q00", "sparql": "SELECT ?s WHERE { ?s <http://ex/sleepy-twice> 0 }"}] + [
            {"_id": "q%02d" % number, "sparql": "SELECT ?s WHERE { ?s <http://ex/twice-test> %d }" % number}
            for number in range(1, 21)]
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(read) + "\n" for read in reads))
        replay = subprocess.Popen(
            [sys.executable, replay_sparql.__file__, "--queries-file", listing, "--target", self.target,
             "--concurrency", "3", "--results-file", results],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, start_new_session=True,
            preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))
        try:
            deadline = time.monotonic() + 20
            while time.monotonic() < deadline and sum(
                    1 for text, *_ in list(SlowStore.log) if "twice-test" in text) < 20:
                time.sleep(0.02)
            time.sleep(0.3)  # the answers reach the replay
            workers = child_processes(replay.pid)
            os.kill(replay.pid, signal.SIGINT)
            stopped = time.monotonic()
            while replay.poll() is None and time.monotonic() - stopped < 5:  # more, all through the clean-up
                try:
                    os.killpg(replay.pid, signal.SIGINT)
                except ProcessLookupError:
                    break
                time.sleep(0.001)
            _, errors = replay.communicate(timeout=20)
            self.assertLess(time.monotonic() - stopped, 2.0)
            self.assertNotIn("During handling of the above exception", errors)
            deadline = time.monotonic() + 5
            while any(process_running(worker) for worker in workers) and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertEqual([worker for worker in workers if process_running(worker)], [])
        finally:
            if replay.poll() is None:
                os.killpg(replay.pid, signal.SIGKILL)
                replay.wait()
        with open(results, encoding="utf-8") as handle:
            records = [json.loads(line) for line in handle][1:]
        self.assertEqual([record["_id"] for record in records], ["q%02d" % number for number in range(1, 21)])

    def test_an_interrupt_during_the_clean_up_is_ignored(self):
        # The same as above, in this process and without timing luck: the second interrupt
        # arrives while the workers are being stopped.
        listing = os.path.join(self.folder.name, "again-list.jsonl")
        results = os.path.join(self.folder.name, "again-results.jsonl")
        reads = [{"_id": "q00", "sparql": "SELECT ?s WHERE { ?s <http://ex/sleepy-again> 0 }"}] + [
            {"_id": "q%02d" % number, "sparql": "SELECT ?s WHERE { ?s <http://ex/again-test> %d }" % number}
            for number in range(1, 21)]
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(read) + "\n" for read in reads))

        def interrupt_once_answered():
            deadline = time.monotonic() + 20
            while time.monotonic() < deadline and sum(
                    1 for text, *_ in list(SlowStore.log) if "again-test" in text) < 20:
                time.sleep(0.02)
            time.sleep(0.3)  # the answers reach the replay
            os.kill(os.getpid(), signal.SIGINT)

        real_stop_workers = replay_sparql.stop_workers

        def stop_workers_interrupted_again(pool):
            os.kill(os.getpid(), signal.SIGINT)
            time.sleep(0.1)  # Python acts on a signal between two steps of this thread
            real_stop_workers(pool)

        before = signal.signal(signal.SIGINT, signal.default_int_handler)  # as in a terminal
        try:
            threading.Thread(target=interrupt_once_answered, daemon=True).start()
            with mock.patch.object(replay_sparql, "stop_workers", stop_workers_interrupted_again), \
                    mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target",
                                                    self.target, "--concurrency", "3", "--results-file", results]), \
                    contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(KeyboardInterrupt):
                    replay_sparql.main()
            self.assertIs(signal.getsignal(signal.SIGINT), signal.default_int_handler)
        finally:
            signal.signal(signal.SIGINT, before)
        with open(results, encoding="utf-8") as handle:
            records = [json.loads(line) for line in handle][1:]
        self.assertEqual([record["_id"] for record in records], ["q%02d" % number for number in range(1, 21)])

    def test_main_leaves_the_interrupt_handler_as_it_found_it(self):
        listing = os.path.join(self.folder.name, "handler-list.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"_id": "q1", "sparql": "SELECT ?s WHERE { ?s <http://ex/handler> 1 }"}) + "\n")
        before = signal.getsignal(signal.SIGINT)
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", self.target]), \
                contextlib.redirect_stdout(io.StringIO()):
            replay_sparql.main()
        self.assertIs(signal.getsignal(signal.SIGINT), before)

    def test_a_worker_that_raises_stops_the_replay_with_its_error(self):
        listing = os.path.join(self.folder.name, "boom-list.jsonl")
        results = os.path.join(self.folder.name, "boom-results.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            for number in range(10):
                word = "boom" if number == 4 else "p"
                handle.write(json.dumps({"_id": "b%02d" % number,
                                         "sparql": "SELECT ?s WHERE { ?s <http://ex/%s> %d }" % (word, number)}) + "\n")
        with mock.patch.object(replay_sparql, "_worker_start", start_a_worker_that_fails), \
                self.assertRaises(RuntimeError) as failed:
            self.run_tool("--queries-file", listing, "--target", self.target, "--results-file", results,
                          "--concurrency", "3")
        self.assertIn("planted failure in a worker", str(failed.exception))
        with open(results, encoding="utf-8") as handle:
            records = [json.loads(line) for line in handle][1:]
        self.assertNotIn("b04", [record["_id"] for record in records])
        self.assertEqual([record["seq"] for record in records], sorted(record["seq"] for record in records))

    def test_concurrency_is_one_or_more(self):
        with self.assertRaises(SystemExit) as stopped:
            self.run_tool("--queries-file", self.listing, "--target", self.target, "--concurrency", "0")
        self.assertIn("--concurrency", str(stopped.exception))


class StopSignals(unittest.TestCase):
    """What the handler of SIGINT and SIGTERM does, without a replay around it."""

    @staticmethod
    def raised_by(stop, signum):
        """What the handler raises for this signal, or None. A KeyboardInterrupt
        that the handler should not raise must fail a test, not end the test run."""
        try:
            stop(signum, None)
        except BaseException as raised:
            return raised
        return None

    def test_a_signal_outside_a_request_is_noted_and_raises_nothing(self):
        stop = replay_sparql.Stop()
        stop.check()  # nothing asked for a stop
        woken = []
        stop.wake = lambda: woken.append(True)
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))
        self.assertEqual((stop.signum, woken), (signal.SIGINT, [True]))
        with self.assertRaises(KeyboardInterrupt):
            stop.check()
        # timeout(1) signals twice, and a second Ctrl-C comes easily: nothing more happens
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))
        self.assertIsNone(self.raised_by(stop, signal.SIGTERM))
        self.assertEqual((stop.signum, woken), (signal.SIGINT, [True]))

    def test_a_signal_inside_a_sequential_request_ends_it(self):
        stop = replay_sparql.Stop()
        stop.in_request = True
        self.assertIsInstance(self.raised_by(stop, signal.SIGINT), KeyboardInterrupt)
        # the second of a pair, while the first still ends the request
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))
        stop = replay_sparql.Stop()
        stop.in_request = True
        ended = self.raised_by(stop, signal.SIGTERM)
        self.assertIsInstance(ended, SystemExit)
        self.assertEqual(ended.code, 128 + signal.SIGTERM)

    def test_a_later_signal_ends_a_replay_that_has_not_begun_to_stop(self):
        stop = replay_sparql.Stop()
        self.assertIsNone(self.raised_by(stop, signal.SIGTERM))
        stop.at -= stop.GRACE - 0.5
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))  # too soon after the first
        stop.at -= 0.5
        # what the first signal stands for
        self.assertIsInstance(self.raised_by(stop, signal.SIGINT), SystemExit)
        # the replay stops now: no signal may cut that short
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))
        self.assertIsNone(self.raised_by(stop, signal.SIGTERM))

    def test_no_signal_ends_a_replay_that_has_begun_to_stop(self):
        stop = replay_sparql.Stop()
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))
        with self.assertRaises(KeyboardInterrupt):
            stop.check()  # the replay stops here and keeps what was answered
        stop.at -= stop.GRACE + 1
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))
        self.assertIsNone(self.raised_by(stop, signal.SIGTERM))
        stop = replay_sparql.Stop()
        stop.in_request = True
        # a sequential replay stops inside its request
        self.assertIsInstance(self.raised_by(stop, signal.SIGINT), KeyboardInterrupt)
        stop.at -= stop.GRACE + 1
        self.assertIsNone(self.raised_by(stop, signal.SIGINT))


def terminal_signals():
    """SIGINT and SIGTERM as a terminal gives them to a program, also when the
    tests run where one of them is ignored."""
    signal.signal(signal.SIGINT, signal.SIG_DFL)
    signal.signal(signal.SIGTERM, signal.SIG_DFL)


class SlowStoreCase(unittest.TestCase):
    """A SlowStore to replay against, and a folder for request lists and results."""

    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        server = QuietServer(("127.0.0.1", 0), SlowStore)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        cls.addClassCleanup(server.server_close)
        cls.addClassCleanup(server.shutdown)
        cls.target = "http://127.0.0.1:%d/sparql" % server.server_address[1]

    def listing(self, name, texts):
        """Writes a request list with these texts; returns its path and a path for the results."""
        path = os.path.join(self.folder.name, name + ".jsonl")
        with open(path, "w", encoding="utf-8") as handle:
            for number, text in enumerate(texts, 1):
                handle.write(json.dumps({"_id": "%s-%02d" % (name, number), "sparql": text}) + "\n")
        return path, os.path.join(self.folder.name, name + ".results.jsonl")

    @staticmethod
    def numbers(results):
        """The place in the list of every record in a results file, in the order of the file."""
        with open(results, encoding="utf-8") as handle:
            return [json.loads(line)["seq"] for line in list(handle)[1:]]

    @staticmethod
    def answered(word):
        """How many requests with this word in their text the store has answered."""
        return sum(1 for text, *_ in list(SlowStore.log) if word in text)

    @staticmethod
    def wait_until(condition, seconds=20):
        deadline = time.monotonic() + seconds
        while not condition() and time.monotonic() < deadline:
            time.sleep(0.02)
        return condition()

    def replay_here(self, listing, results, *options, expect):
        """Replays in this process, with the signal handlers a terminal gives a
        program; returns what ended the replay and what it wrote to stderr."""
        defaults = {signal.SIGINT: signal.default_int_handler, signal.SIGTERM: signal.SIG_DFL}
        before = {signum: signal.signal(signum, handler) for signum, handler in defaults.items()}
        errors = io.StringIO()
        ended = None
        try:
            with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target",
                                                 self.target, "--results-file", results, *options]), \
                    contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(errors):
                try:
                    replay_sparql.main()
                except BaseException as raised:  # a KeyboardInterrupt in the wrong place fails a test, not the run
                    ended = raised
            if not isinstance(ended, expect):
                self.fail("the replay ended with %r, not with %s" % (ended, expect.__name__))
            for signum, handler in defaults.items():
                self.assertIs(signal.getsignal(signum), handler)  # main leaves them as it found them
        finally:
            for signum, handler in before.items():
                signal.signal(signum, handler)
        return ended, errors.getvalue()

    def run_tool(self, *arguments):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--target", self.target, *arguments]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        return output.getvalue()


class Stopping(SlowStoreCase):
    """A replay that is stopped while its main thread is busy, by SIGTERM, or
    by the loss of a worker keeps what was answered."""

    def one_fast_then_slow(self, word):
        """Twelve reads: the first takes 40 ms, the others 200 ms. With two workers and
        two more reads handed out ahead of them, the first read is the first answer."""
        return (["SELECT ?s WHERE { ?s <http://ex/%s> 1 }" % word]
                + ["SELECT ?s WHERE { ?s <http://ex/%s-slow> %d }" % (word, number) for number in range(2, 13)])

    def test_a_signal_while_an_answer_is_written_loses_nothing(self):
        # The signal comes while the replay writes the first record. The three reads behind
        # it have been answered by then and have not been collected; the fifth was not sent.
        listing, results = self.listing("busy", self.one_fast_then_slow("busy"))
        line = replay_sparql.result_line

        def line_with_a_signal(record):
            if record["seq"] == 1:
                self.wait_until(lambda: self.answered("ex/busy") >= 4)
                time.sleep(0.3)  # the answers reach the replay
                os.kill(os.getpid(), signal.SIGINT)
                time.sleep(0.1)  # Python acts on a signal between two steps of this thread
            return line(record)

        start_workers = replay_sparql.start_workers
        handed_out = []

        def start_and_note_the_hand_outs(settings, count):
            pool = start_workers(settings, count)
            submit = pool.submit

            def noting(function, seq, query):
                handed_out.append(seq)
                return submit(function, seq, query)
            pool.submit = noting
            return pool

        with mock.patch.object(replay_sparql, "result_line", line_with_a_signal), \
                mock.patch.object(replay_sparql, "start_workers", start_and_note_the_hand_outs):
            _, errors = self.replay_here(listing, results, "--concurrency", "2", expect=KeyboardInterrupt)
        self.assertEqual(self.numbers(results), [1, 2, 3, 4])
        self.assertIn("Stopped by SIGINT after 4 of 12 requests had been answered.", errors)
        self.assertEqual(handed_out, [1, 2, 3, 4])  # nothing was handed out after the signal

    def test_signals_while_a_backlog_is_written_lose_nothing(self):
        # The first read takes 200 ms and the others 40 ms, so some wait for the first and are
        # then written in one go. A signal comes while the first of them is written, and
        # another while the third is: that one is late enough to end a replay which has not
        # begun to stop, and would then lose the record being written.
        listing, results = self.listing("backlog", ["SELECT ?s WHERE { ?s <http://ex/backlog-slow> 1 }"] + [
            "SELECT ?s WHERE { ?s <http://ex/backlog> %d }" % number for number in range(2, 13)])
        line = replay_sparql.result_line

        def line_with_a_signal(record):
            if record["seq"] in (1, 3):
                os.kill(os.getpid(), signal.SIGINT)
                time.sleep(0.1)  # Python acts on a signal between two steps of this thread
            return line(record)

        with mock.patch.object(replay_sparql, "result_line", line_with_a_signal), \
                mock.patch.object(replay_sparql.Stop, "GRACE", 0.0):
            self.replay_here(listing, results, "--concurrency", "2", expect=KeyboardInterrupt)
        kept = self.numbers(results)
        self.assertGreaterEqual(len(kept), 5)  # the four that waited, at least
        self.assertEqual(kept, list(range(1, len(kept) + 1)))

    def test_an_error_while_a_record_is_written_keeps_the_other_answers(self):
        listing, results = self.listing("broke", self.one_fast_then_slow("broke"))
        line = replay_sparql.result_line

        def line_that_fails_once(record):
            if record["seq"] == 1:
                self.wait_until(lambda: self.answered("ex/broke") >= 4)
                time.sleep(0.3)  # the answers reach the replay
                raise OSError("planted: no room for the first record")
            return line(record)

        with mock.patch.object(replay_sparql, "result_line", line_that_fails_once):
            ended, errors = self.replay_here(listing, results, "--concurrency", "2", expect=OSError)
        self.assertIn("planted", str(ended))
        self.assertEqual(self.numbers(results), [2, 3, 4])
        self.assertNotIn("Stopped by", errors)

    def test_a_worker_that_is_killed_keeps_the_answers_that_waited(self):
        # the first read takes 5 s; the 20 behind it wait for it when a worker is killed
        listing, results = self.listing("lost", ["SELECT ?s WHERE { ?s <http://ex/sleepy-lost> 0 }"] + [
            "SELECT ?s WHERE { ?s <http://ex/lost> %d }" % number for number in range(1, 21)])
        start_workers = replay_sparql.start_workers

        def start_and_kill_one_later(settings, count):
            pool = start_workers(settings, count)

            def kill_one():
                self.wait_until(lambda: self.answered("ex/lost") >= 20)
                time.sleep(0.3)  # the answers reach the replay
                next(iter(pool._processes.values())).kill()
            threading.Thread(target=kill_one, daemon=True).start()
            return pool

        with mock.patch.object(replay_sparql, "start_workers", start_and_kill_one_later):
            ended, _ = self.replay_here(listing, results, "--concurrency", "3", expect=SystemExit)
        self.assertIn("A worker process stopped unexpectedly after 20 of 21 requests had been answered", str(ended))
        self.assertEqual(self.numbers(results), list(range(2, 22)))

    @unittest.skipUnless(os.path.isdir("/proc/self"), "needs /proc to find the worker processes")
    def test_a_replay_that_is_terminated_keeps_what_was_answered(self):
        # kill and docker stop send SIGTERM to the replay alone. timeout(1) without -s INT sends
        # it to the replay's process group as well, which ends the workers at once.
        for to, send in (("alone", os.kill), ("group", os.killpg)):
            with self.subTest(to=to):
                word = "ex/term-%s" % to
                listing, results = self.listing("term-" + to, ["SELECT ?s WHERE { ?s <http://ex/sleepy-term> 0 }"] + [
                    "SELECT ?s WHERE { ?s <http://%s> %d }" % (word, number) for number in range(1, 21)])
                replay = subprocess.Popen(
                    [sys.executable, replay_sparql.__file__, "--queries-file", listing, "--target", self.target,
                     "--concurrency", "3", "--results-file", results],
                    stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, start_new_session=True,
                    preexec_fn=terminal_signals)
                try:
                    self.assertTrue(self.wait_until(lambda: self.answered(word) >= 20))
                    time.sleep(0.3)  # the answers reach the replay
                    workers = child_processes(replay.pid)
                    self.assertGreaterEqual(len(workers), 3)
                    send(replay.pid, signal.SIGTERM)
                    stopped = time.monotonic()
                    _, errors = replay.communicate(timeout=20)
                    self.assertLess(time.monotonic() - stopped, 2.0)  # it does not wait for the 5 s read
                    self.wait_until(lambda: not any(process_running(worker) for worker in workers), 5)
                    self.assertEqual([worker for worker in workers if process_running(worker)], [])
                finally:
                    if replay.poll() is None:
                        os.killpg(replay.pid, signal.SIGKILL)
                        replay.wait()
                self.assertEqual(replay.returncode, 128 + signal.SIGTERM)
                self.assertIn("Stopped by SIGTERM after 20 of 21 requests had been answered.", errors)
                self.assertNotIn("Traceback", errors)
                self.assertEqual(self.numbers(results), list(range(2, 22)))

    def test_a_sequential_replay_ends_the_request_in_flight_and_keeps_those_before(self):
        for signum, expect in ((signal.SIGINT, KeyboardInterrupt), (signal.SIGTERM, SystemExit)):
            with self.subTest(signal=signum.name):
                word = "ex/one-by-one-%s" % signum.name.lower()
                listing, results = self.listing("one-by-one-" + signum.name, [
                    "SELECT ?s WHERE { ?s <http://%s> 1 }" % word, "SELECT ?s WHERE { ?s <http://%s> 2 }" % word,
                    "SELECT ?s WHERE { ?s <http://%s-sleepy> 3 }" % word, "SELECT ?s WHERE { ?s <http://%s> 4 }" % word])

                def signal_during_the_third():
                    self.wait_until(lambda: any(word + "-sleepy" in text for text in list(SlowStore.arrived)))
                    time.sleep(0.2)
                    if signal.getsignal(signum) == signal.SIG_DFL:
                        return  # nothing handles it: it would end the test run. The replay now ends by itself.
                    os.kill(os.getpid(), signum)
                threading.Thread(target=signal_during_the_third, daemon=True).start()
                started = time.monotonic()
                ended, errors = self.replay_here(listing, results, expect=expect)
                self.assertLess(time.monotonic() - started, 3.0)  # it does not wait for the 5 s read
                if signum == signal.SIGTERM:
                    self.assertEqual(ended.code, 128 + signal.SIGTERM)
                self.assertEqual(self.numbers(results), [1, 2])
                self.assertIn("Stopped by %s after 2 of 4 requests had been answered." % signum.name, errors)

    def test_a_signal_between_two_sequential_requests_stops_before_the_next(self):
        listing, results = self.listing("between", [
            "SELECT ?s WHERE { ?s <http://ex/between> %d }" % number for number in range(1, 6)])
        line = replay_sparql.result_line

        def line_with_a_signal(record):
            if record["seq"] == 2:
                os.kill(os.getpid(), signal.SIGINT)
                time.sleep(0.1)  # Python acts on a signal between two steps of this thread
            return line(record)

        with mock.patch.object(replay_sparql, "result_line", line_with_a_signal):
            self.replay_here(listing, results, expect=KeyboardInterrupt)
        self.assertEqual(self.numbers(results), [1, 2])  # the second is kept
        self.assertEqual(self.answered("ex/between"), 2)  # and the third was not sent

    def test_a_replay_that_ends_keeps_no_handler(self):
        listing, results = self.listing("handlers", ["SELECT ?s WHERE { ?s <http://ex/handlers> 1 }"])
        for options in ((), ("--concurrency", "2")):
            before = {signum: signal.getsignal(signum) for signum in (signal.SIGINT, signal.SIGTERM)}
            self.run_tool("--queries-file", listing, "--results-file", results, *options)
            self.assertEqual({signum: signal.getsignal(signum) for signum in before}, before)
            self.assertEqual(self.numbers(results), [1])


class LoadFigures(SlowStoreCase):
    """What the report of a replay with several requests at a time counts."""

    def figures(self, output):
        return [float(re.search(pattern, output).group(1)) for pattern in (
            r"Wall time     : (-?[\d.]+) s", r"Throughput    : ([\d.]+) requests/s",
            r"In flight     : ([\d.]+) requests")]

    def test_throughput_counts_what_succeeded_and_a_duration_leaves_out_the_wait_for_a_worker(self):
        # twelve reads of 200 ms, two at a time and two more handed out ahead; every third is refused
        listing, results = self.listing("figures", [
            "SELECT ?s WHERE { ?s <http://ex/slow-%s> %d }" % ("refused" if number % 3 == 0 else "fine", number)
            for number in range(1, 13)])
        output = self.run_tool("--queries-file", listing, "--results-file", results, "--concurrency", "2")
        wall, rate, _ = self.figures(output)
        self.assertIn("Errors        : 4", output)
        self.assertIn("the 4 that failed are not counted", output)
        self.assertAlmostEqual(rate, 8 / wall, delta=8 / wall * 0.15)
        with open(results, encoding="utf-8") as handle:
            durations = sorted(json.loads(line)["duration_ms"] for line in list(handle)[1:])
        self.assertGreaterEqual(durations[0], 200)
        # measured by the worker around the request; from the hand-out on it would be 400 ms for most
        self.assertLess(durations[len(durations) // 2], 300)

    def test_throughput_and_in_flight_count_every_kind_of_request(self):
        # four updates of 200 ms, each alone, and two reads of 40 ms
        listing, results = self.listing("kinds", [
            "INSERT DATA { GRAPH <http://g/1> { <http://ex/s> <http://ex/slow-write> %d } }" % number
            for number in range(1, 5)] + ["SELECT ?s WHERE { ?s <http://ex/after-writes> %d }" % number
                                          for number in (1, 2)])
        output = self.run_tool("--queries-file", listing, "--results-file", results, "--concurrency", "2")
        wall, rate, flying = self.figures(output)
        self.assertAlmostEqual(rate, 6 / wall, delta=6 / wall * 0.2)
        self.assertGreater(flying, 0.7)  # the reads alone would make it 0.1

    def test_a_duration_leaves_out_the_answer_check(self):
        check = answers.answer_signature

        def slow_check(*arguments, **options):
            time.sleep(0.3)
            return check(*arguments, **options)
        settings = replay_sparql.Settings(
            target=self.target, timeout=10, access_token=None, pad_scope=0, pad_graphs=None, scope_encoding="from",
            answer_check=True, max_answer_bytes=1 << 20, keep_alive=False)
        query = {"_id": "q", "event_start": None, "method": "POST",
                 "sparql": "SELECT ?s WHERE { ?s <http://ex/checked> 1 }"}
        with mock.patch.object(answers, "answer_signature", slow_check):
            record, check_time, _ = replay_sparql.replay_one(1, query, settings)
        self.assertEqual(record["rows"], 1)
        self.assertLess(record["duration"], 0.25)
        self.assertGreaterEqual(check_time, 0.3)

    def test_the_wall_time_with_workers_keeps_the_time_of_the_answer_check(self):
        # the workers check answers while other requests are in flight, so that time cannot be taken out
        listing, _ = self.listing("wall", ["SELECT ?s WHERE { ?s <http://ex/wall> %d }" % number
                                           for number in range(1, 7)])
        replay_all = replay_sparql.replay_all

        def with_a_long_check(*arguments, **options):
            for record, check_time, rewrite_time in replay_all(*arguments, **options):
                yield record, check_time + 1.0, rewrite_time

        with mock.patch.object(replay_sparql, "replay_all", with_a_long_check):
            output = self.run_tool("--queries-file", listing, "--concurrency", "2")
        wall, _, _ = self.figures(output)
        self.assertGreater(wall, 0.05)
        self.assertIn("Answer check  : 6.0 s", output)


class KeepingStore(http.server.BaseHTTPRequestHandler):
    """A SPARQL endpoint that keeps connections open (HTTP/1.1) and notes which
    connection brought which request. Words in the text make it misbehave:
    close-after (answer, then close the connection without saying so), drop-once
    (close the connection without an answer, the first time the text comes in),
    refuse (always do that), reject (answer 400), wait (take 40 ms), stall (take
    1 s), cut500 (answer 500 and close the connection half-way through the body)."""
    protocol_version = "HTTP/1.1"
    connections = 0
    log = []  # (number of the connection, text)
    dropped = set()
    lock = threading.Lock()

    def log_message(self, *args):
        pass

    def setup(self):
        super().setup()
        with self.lock:
            type(self).connections += 1
            self.number = type(self).connections

    def do_POST(self):
        fields = urllib.parse.parse_qs(self.rfile.read(int(self.headers.get("Content-Length", 0))).decode())
        text = fields.get("query", fields.get("update"))[0]
        with self.lock:
            self.log.append((self.number, text))
            drop = "refuse" in text or ("drop-once" in text and text not in self.dropped)
            self.dropped.add(text)
        if drop:
            self.close_connection = True
            return
        if "wait" in text:
            time.sleep(0.04)
        if "stall" in text:
            time.sleep(1.0)
        if "cut500" in text:
            self.send_response(500)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Content-Length", "100")
            self.end_headers()
            self.wfile.write(b"Internal error, and then the connection ends")  # not the 100 bytes announced
            self.close_connection = True
            return
        status, body = (400, b"Parse error: no such thing") if "reject" in text else (200, select([{"x": lit(text)}]))
        self.send_response(status)
        self.send_header("Content-Type", JSON if status == 200 else "text/plain")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)
        if "close-after" in text:
            self.close_connection = True


class KeptConnections(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        cls.targets = {}
        for name, handler in (("keeping", KeepingStore), ("closing", SlowStore)):
            server = QuietServer(("127.0.0.1", 0), handler)
            threading.Thread(target=server.serve_forever, daemon=True).start()
            cls.addClassCleanup(server.server_close)
            cls.addClassCleanup(server.shutdown)
            cls.targets[name] = "http://127.0.0.1:%d/sparql" % server.server_address[1]

    def replay(self, requests, *options, target="keeping"):
        """Replays the list; returns (report, records by _id, header of the results file, what the store noted
        after the request that checks the endpoint)."""
        listing = os.path.join(self.folder.name, "%s.list.jsonl" % self.id())
        results = os.path.join(self.folder.name, "%s.results.jsonl" % self.id())
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(request) + "\n" for request in requests))
        KeepingStore.log.clear()
        KeepingStore.dropped.clear()
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target",
                                             self.targets[target], "--results-file", results, *options]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        records, meta = compare_results.load(results)
        return output.getvalue(), records, meta, KeepingStore.log[1:]

    @staticmethod
    def read(number, word="p"):
        return {"_id": "k%02d" % number, "sparql": "SELECT ?s WHERE { ?s <http://ex/%s> %d }" % (word, number)}

    def test_reads_share_a_connection_and_updates_get_their_own(self):
        requests = [self.read(1), self.read(2), self.read(3, "close-after"), self.read(4), self.read(5, "drop-once"),
                    {"_id": "k06", "sparql": "INSERT DATA { <http://ex/s> <http://ex/p> 6 }"},
                    self.read(7), self.read(8, "reject"), self.read(9), self.read(10, "refuse"), self.read(11)]
        report, records, meta, log = self.replay(requests, "--keep-alive")
        self.assertTrue(meta["keep_alive"])
        first = log[0][0]  # the connection of the first read: the one after the check of the endpoint
        connection_of = {}
        for number, text in log:
            connection_of.setdefault(re.search(r"/p> 6|\d+ }$", text).group().strip("/p> }"), []).append(number - first)
        self.assertEqual(connection_of, {
            "1": [0], "2": [0], "3": [0],  # one connection, until the store closes it after read 3
            "4": [1],
            "5": [1, 2],                   # not answered on the connection that was open: sent once more on a new one
            "6": [3],                      # the update: a connection of its own
            "7": [2], "8": [2], "9": [2],  # an answer with status 400 leaves the connection open
            "10": [2, 4],                  # no answer on the new connection either: not sent a third time
            "11": [5]})
        self.assertEqual([key for key, record in records.items() if record.get("opened_connection")],
                         ["k01", "k04", "k05", "k10", "k11"])
        # Read 4 goes out twice only if the end of the connection after read 3 had not come in yet when it was sent.
        twice = [key for key, record in records.items() if record.get("sent_twice")]
        self.assertIn(twice, (["k05", "k10"], ["k04", "k05", "k10"]))
        self.assertIn("Connections   : kept open; 5 opened for 10 reads; %d reads went out a second time, because "
                      "a kept connection closed before their answer" % len(twice), report)
        self.assertEqual([(record["status"], record["error_class"]) for record in records.values()],
                         [(200, None)] * 7 + [(400, "rejected"), (200, None), (None, "connection"), (200, None)])
        self.assertEqual(records["k08"]["error"], "Parse error: no such thing")
        self.assertIn("closed connection without response", records["k10"]["error"])
        self.assertEqual((records["k05"]["rows"], records["k09"]["rows"]), (1, 1))

    def test_a_first_request_without_an_answer_is_not_sent_again(self):
        _, records, _, log = self.replay([self.read(1, "drop-once"), self.read(2)], "--keep-alive")
        self.assertEqual([text[-5:] for _, text in log], ["> 1 }", "> 2 }"])  # the connection was new: sent once
        self.assertEqual([record["error_class"] for record in records.values()], ["connection", None])

    def test_without_the_option_every_request_opens_a_connection(self):
        report, records, meta, log = self.replay([self.read(number) for number in range(1, 6)])
        self.assertFalse(meta["keep_alive"])
        self.assertEqual(len({number for number, _ in log}), 5)
        self.assertNotIn("Connections   :", report)
        self.assertFalse(any("opened_connection" in record for record in records.values()))

    def test_a_store_that_closes_every_connection_shows_in_the_report(self):
        report, records, _, _ = self.replay([self.read(number) for number in range(1, 5)], "--keep-alive",
                                            target="closing")
        self.assertIn("Connections   : kept open; 4 opened for 4 reads\n", report)
        self.assertEqual([record["rows"] for record in records.values()], [1] * 4)

    def test_every_worker_keeps_its_own_connection(self):
        requests = [self.read(number, "wait") for number in range(1, 13)]
        report, records, meta, log = self.replay(requests, "--keep-alive", "--concurrency", "3")
        self.assertEqual((meta["keep_alive"], meta["concurrency"]), (True, 3))
        self.assertEqual(len(log), 12)
        self.assertEqual(len({number for number, _ in log}), 3)
        self.assertIn("Connections   : kept open; 3 opened for 12 reads\n", report)
        self.assertEqual(sum(1 for record in records.values() if record.get("opened_connection")), 3)
        self.assertEqual([record["rows"] for record in records.values()], [1] * 12)

    def test_requests_of_an_unknown_kind_get_a_connection_of_their_own(self):
        # a write that classify() does not recognise: it may never be sent twice
        write = "DEFINE sql:log-enable 3 INSERT DATA { <http://ex/s> <http://ex/drop-once> 3 }"
        self.assertEqual(replay_sparql.classify(write), "other")
        requests = [self.read(1), self.read(2), {"_id": "k03", "sparql": write}, self.read(4)]
        report, records, _, log = self.replay(requests, "--keep-alive")
        arrivals = [number for number, text in log if text == write]
        self.assertEqual(len(arrivals), 1)  # its connection ended without an answer, and it was not sent again
        self.assertNotIn(arrivals[0], [number for number, text in log if text != write])
        self.assertEqual((records["k03"]["kind"], records["k03"]["error_class"]), ("other", "connection"))
        self.assertNotIn("sent_twice", records["k03"])
        self.assertIn("Connections   : kept open; 1 opened for 3 reads\n", report)

    def test_a_connection_the_store_closed_is_not_used_again(self):
        kept = replay_sparql.KeptConnection(self.targets["keeping"], 5)
        self.addCleanup(kept.close)
        headers = {"Content-Type": "application/x-www-form-urlencoded", "Accept": JSON}

        def form(text):
            return urllib.parse.urlencode({"query": text}).encode()
        self.assertEqual(kept.post(form("SELECT ?s WHERE { ?s <http://ex/close-after> 1 }"), headers)[0], 200)
        deadline = time.monotonic() + 5  # the end of the connection reaches the client
        while kept.idle() and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertFalse(kept.idle())
        self.assertEqual(kept.post(form("SELECT ?s WHERE { ?s <http://ex/p> 2 }"), headers)[0], 200)
        self.assertEqual((kept.opened, kept.resent), (2, 0))  # nothing was sent on the closed connection
        time.sleep(0.05)
        self.assertTrue(kept.idle())  # a connection the store keeps open stays in use
        self.assertEqual(kept.post(form("SELECT ?s WHERE { ?s <http://ex/p> 3 }"), headers)[0], 200)
        self.assertEqual((kept.opened, kept.resent), (2, 0))

    def test_after_a_timeout_the_next_read_gets_its_own_answer(self):
        requests = [self.read(1), self.read(2, "stall"), self.read(3)]
        _, records, _, _ = self.replay(requests, "--keep-alive", "--timeout", "0.3")
        self.assertEqual((records["k02"]["status"], records["k02"]["error_class"]), (None, "timeout"))
        self.assertTrue(records["k03"].get("opened_connection"))
        expected = answers.answer_signature("select", 200, JSON, select([{"x": lit(requests[2]["sparql"])}]))
        self.assertEqual({key: records["k03"].get(key) for key in expected}, expected)

    def test_an_error_answer_that_is_cut_off_keeps_its_status(self):
        requests = [self.read(1), self.read(2, "cut500"), self.read(3)]
        for options in ((), ("--keep-alive",)):
            _, records, _, _ = self.replay(requests, *options)
            self.assertEqual((records["k02"]["status"], records["k02"]["error_class"]), (500, "server-error"),
                             options)
            self.assertEqual(records["k03"]["rows"], 1, options)

    def test_a_refused_connection_is_not_counted_as_opened(self):
        with socket.socket() as unused:
            unused.bind(("127.0.0.1", 0))
            port = unused.getsockname()[1]
        kept = replay_sparql.KeptConnection("http://127.0.0.1:%d/sparql" % port, 2)
        with self.assertRaises(ConnectionRefusedError):
            kept.post(b"query=ASK%7B%7D", {"Content-Type": "application/x-www-form-urlencoded"})
        self.assertEqual((kept.opened, kept.resent, kept.connection), (0, 0, None))

    def test_an_ipv6_address_keeps_its_default_port(self):
        for target, kind, host, port in (
                ("http://[::1]/sparql", http.client.HTTPConnection, "::1", 80),
                ("https://[::1]/sparql", http.client.HTTPSConnection, "::1", 443),
                ("http://[::1]:8890/sparql", http.client.HTTPConnection, "::1", 8890),
                ("http://localhost/sparql", http.client.HTTPConnection, "localhost", 80)):
            connection = replay_sparql.KeptConnection(target, 1).open()  # does not connect yet
            self.assertIsInstance(connection, kind)
            self.assertEqual((connection.host, connection.port), (host, port), target)

    def test_comparison_names_how_the_reads_were_sent(self):
        requests = [self.read(number) for number in range(1, 4)]
        files = {}
        for name, options in (("new", ()), ("kept", ("--keep-alive",))):
            self.replay(requests, *options)
            files[name] = os.path.join(self.folder.name, "%s.jsonl" % name)
            os.replace(os.path.join(self.folder.name, "%s.results.jsonl" % self.id()), files[name])

        def compared(first, second):
            output = io.StringIO()
            with mock.patch.object(sys, "argv", ["compare_results.py", files[first], files[second]]), \
                    contextlib.redirect_stdout(output):
                compare_results.main()
            return output.getvalue()
        report = compared("new", "kept")
        self.assertIn("reads over connections kept open)", report.split("\n")[3])  # the candidate line
        self.assertNotIn("kept open", report.split("\n")[2])
        self.assertIn("Note      : one replay sent its reads over connections kept open, the other over a new "
                      "connection per request.", report)
        self.assertNotIn("Note      : one replay sent", compared("kept", "kept"))


class HandOut(unittest.TestCase):
    def test_reads_are_handed_out_at_most_one_round_ahead_and_other_requests_run_alone(self):
        workers = 3
        queries = [{"_id": "h%02d" % number, "sparql": "SELECT * WHERE { ?s ?p %d }" % number} for number in range(40)]
        queries[17] = {"_id": "h17", "sparql": "INSERT DATA { <http://ex/s> <http://ex/p> 17 }"}
        queries[29] = {"_id": "h29", "sparql": "FROBNICATE <http://ex/g>"}
        lock = threading.Lock()
        running, alone, handed_out, most = set(), {}, [], [0]

        def replay(seq, query):  # stands in for _worker_replay
            with lock:
                running.add(seq)
                if replay_sparql.classify(query["sparql"]) != "select":
                    alone[query["_id"]] = len(running) == 1
            time.sleep(0.003)
            with lock:
                running.discard(seq)
            return {"seq": seq, "_id": query["_id"], "sparql": None}, 0.0, 0.0

        with concurrent.futures.ThreadPoolExecutor(workers) as pool:
            submit = pool.submit

            def counting_submit(function, *arguments):
                with lock:
                    most[0] = max(most[0], 1 + sum(1 for future in handed_out if not future.done()))
                future = submit(function, *arguments)
                handed_out.append(future)
                return future
            pool.submit = counting_submit
            with mock.patch.object(replay_sparql, "_worker_replay", replay):
                records = [record for record, _, _ in replay_sparql.replay_all(queries, None, pool, workers)]
        self.assertLessEqual(most[0], 2 * workers)
        self.assertGreater(most[0], workers)  # reads do wait for a worker in the pool
        self.assertEqual([record["seq"] for record in records], list(range(1, 41)))
        self.assertEqual([record["sparql"] for record in records], [query["sparql"] for query in queries])
        self.assertEqual(alone, {"h17": True, "h29": True})


class HeaderStore(http.server.BaseHTTPRequestHandler):
    """A SPARQL endpoint that keeps connections open and notes the headers of
    every request. It answers a query with its own text and an update with
    nothing."""
    protocol_version = "HTTP/1.1"
    log = []  # (text, {lower-case name: value})
    lock = threading.Lock()

    def log_message(self, *args):
        pass

    def do_POST(self):
        fields = urllib.parse.parse_qs(self.rfile.read(int(self.headers.get("Content-Length", 0))).decode())
        text = fields.get("query", fields.get("update"))[0]
        self.answer(text, select([{"x": lit(text)}]) if "query" in fields else b"")

    def do_GET(self):
        # what a followed redirect would send
        self.answer("GET " + self.path, select([{"x": lit("elsewhere")}]))

    def answer(self, text, body):
        with self.lock:
            self.log.append((text, {name.lower(): value for name, value in self.headers.items()}))
        self.send_response(200)
        self.send_header("Content-Type", JSON)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class Redirector(http.server.BaseHTTPRequestHandler):
    """An endpoint that answers with a redirect to ``location``: every request,
    or every request but the replay's check of the endpoint."""
    protocol_version = "HTTP/1.1"
    code, location, check_ok = 302, None, False

    def log_message(self, *args):
        pass

    def do_POST(self):
        fields = urllib.parse.parse_qs(self.rfile.read(int(self.headers.get("Content-Length", 0))).decode())
        if self.check_ok and fields.get("query") == ["SELECT * WHERE {} LIMIT 1"]:
            body = select([{}], variables=())
            self.send_response(200)
            self.send_header("Content-Type", JSON)
        else:
            body = b""
            self.send_response(self.code)
            self.send_header("Location", self.location)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class Headers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        targets = []
        for handler in (HeaderStore, Redirector):
            server = QuietServer(("127.0.0.1", 0), handler)
            threading.Thread(target=server.serve_forever, daemon=True).start()
            cls.addClassCleanup(server.server_close)
            cls.addClassCleanup(server.shutdown)
            targets.append("http://127.0.0.1:%d/sparql" % server.server_address[1])
        cls.target, cls.redirector = targets
        # another name for the same store: a redirect to another host
        Redirector.location = cls.target.replace("127.0.0.1", "localhost").replace("/sparql", "/elsewhere")

    def replay(self, *options, name="run", target=None, output=None):
        """Replays two reads with an update between them; returns (report, the _meta of the results file, the
        text of that file, what the store noted, the path of that file)."""
        listing = os.path.join(self.folder.name, "%s.list.jsonl" % self.id())
        results = os.path.join(self.folder.name, "%s.%s.results.jsonl" % (self.id(), name))
        requests = [{"_id": "h1", "sparql": "SELECT ?s WHERE { ?s ?p 1 }"},
                    {"_id": "h2", "sparql": "INSERT DATA { <http://ex/s> <http://ex/p> 2 }"},
                    {"_id": "h3", "sparql": "SELECT ?s WHERE { ?s ?p 3 }"}]
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(request) + "\n" for request in requests))
        HeaderStore.log.clear()
        output = io.StringIO() if output is None else output
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing,
                                             "--target", target or self.target,
                                             "--results-file", results, *options]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        with open(results, encoding="utf-8") as handle:
            text = handle.read()
        return output.getvalue(), json.loads(text.splitlines()[0])["_meta"], text, list(HeaderStore.log), results

    def refused(self, *options):
        """Runs a replay that must stop before it sends anything; returns (the reason it gave, that reason with
        everything it printed)."""
        out, err = io.StringIO(), io.StringIO()
        with self.assertRaises(SystemExit) as caught, contextlib.redirect_stderr(err):
            self.replay(*options, output=out)
        self.assertEqual(HeaderStore.log, [])
        reason = str(caught.exception.code)
        return reason, reason + out.getvalue() + err.getvalue()

    def compare(self, baseline, candidate):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["compare_results.py", baseline, candidate]), \
                contextlib.redirect_stdout(output):
            compare_results.main()
        return output.getvalue()

    def test_every_request_carries_the_headers(self):
        for mode in ([], ["--keep-alive"], ["--concurrency", "2"], ["--concurrency", "2", "--keep-alive"]):
            with self.subTest(mode=mode):
                report, meta, _, log, _ = self.replay("--header", "mu-auth-sudo: true",
                                                      "--header", "  X-Extra  :  two words ", *mode)
                self.assertEqual(len(log), 4)  # the check of the endpoint, then the three requests
                for text, headers in log:
                    self.assertEqual(headers.get("mu-auth-sudo"), "true", text)
                    self.assertEqual(headers.get("x-extra"), "two words", text)
                    self.assertEqual(headers.get("content-type"), "application/x-www-form-urlencoded", text)
                self.assertEqual(meta["headers"], ["mu-auth-sudo: true", "X-Extra: two words"])
                self.assertIn("Headers sent  : mu-auth-sudo: true; X-Extra: two words", report)
        report, meta, _, log, _ = self.replay()
        self.assertFalse(any("mu-auth-sudo" in headers for _, headers in log))
        self.assertEqual(meta["headers"], [])
        self.assertNotIn("Headers sent", report)

    def test_a_value_in_latin_1_or_with_a_tab_is_sent_as_given(self):
        _, meta, _, log, _ = self.replay("--header", "X-Name: café", "--header", "X-Tab: a\tb")
        self.assertEqual(len(log), 4)
        for _, headers in log:
            self.assertEqual((headers.get("x-name"), headers.get("x-tab")), ("café", "a\tb"))
        self.assertEqual(meta["headers"], ["X-Name: café", "X-Tab: a\tb"])

    def test_a_header_that_cannot_be_sent_is_refused_before_any_request(self):
        # every value holds s3cret: no refusal may show it
        cases = [(["--header", "no colon s3cret"], "--header number 1: give it as 'NAME: VALUE'"),
                 (["--header", ": s3cret"], "give it as 'NAME: VALUE'"),
                 (["--header", "two words: s3cret"], "give it as 'NAME: VALUE'"),
                 (["--header", ""], "give it as 'NAME: VALUE'"),
                 (["--header", "   "], "give it as 'NAME: VALUE'"),
                 (["--header", "X-A: 1", "--header", "s3cret"], "--header number 2: give it as 'NAME: VALUE'"),
                 (["--header", "X-Evil: s3cret\r\nHost: b"], "--header X-Evil: a value cannot span lines"),
                 (["--header", "X-Evil: s3cret\nb"], "cannot span lines"),
                 (["--header", "X-Evil: s3cret\rb"], "cannot span lines"),
                 (["--header", "X-Evil: s3cret\r\n folded"], "cannot span lines"),
                 (["--header", "X-Evil: s3cret\x01b"], "--header X-Evil: a value cannot hold control characters"),
                 (["--header", "X-Evil: s3cret\x0bb"], "cannot hold control characters"),
                 (["--header", "X-Evil: s3cret\x7fb"], "cannot hold control characters"),
                 (["--header", "X-Mark: s3cret ✓"], "Latin-1"),
                 (["--header", "X-A: 1", "--header", "x-a: s3cret"], "--header x-a: given more than once"),
                 (["--header", "Authorization: Basic s3cret", "--access-token", "t0ken"], "--access-token"),
                 (["--header", "authorization: Basic s3cret", "--access-token", "t0ken"], "--access-token"),
                 (["--access-token", "s3cret\rt0ken"], "--access-token: a value cannot span lines"),
                 (["--access-token", "s3cret\x01t0ken"], "--access-token: a value cannot hold control characters"),
                 (["--access-token", "s3cret✓"], "--access-token: HTTP sends a header value as Latin-1")]
        for name in ("Content-Type", "content-length", "accept", "Host", "Connection", "Keep-Alive",
                     "Transfer-Encoding", "TE", "upgrade", "Accept-Encoding", "content-encoding"):
            cases.append((["--header", name + ": s3cret"], "--header %s: the replay controls that header itself" % name))
        for options, reason in cases:
            with self.subTest(options=options):
                given, shown = self.refused(*options)
                self.assertIn(reason, given)
                self.assertNotIn("s3cret", shown)
                self.assertNotIn("t0ken", shown)

    def test_a_header_that_cannot_be_read_is_refused_without_showing_it(self):
        for text in ("Authorization Bearer s3cret", "Authorization=Bearer s3cret", "Cookie id=s3cret", "s3cret",
                     "X Api Key: s3cret"):
            with self.subTest(text=text):
                given, shown = self.refused("--header", text)
                self.assertIn("give it as 'NAME: VALUE'", given)
                self.assertNotIn("s3cret", shown)

    def test_words_left_over_on_the_command_line_are_not_shown_next_to_a_header_or_a_token(self):
        # the quotes forgotten: the shell hands over three words
        given, shown = self.refused("--header", "Authorization:", "Bearer", "s3cret")
        self.assertEqual(given, "2")
        self.assertIn("2 unrecognized arguments, not shown", shown)
        self.assertIn("--header 'NAME: VALUE'", shown)
        self.assertNotIn("s3cret", shown)
        self.assertNotIn("Bearer", shown)
        given, shown = self.refused("--access-token", "t0ken", "s3cret")
        self.assertIn("1 unrecognized argument, not shown", shown)
        self.assertNotIn("s3cret", shown)
        self.assertNotIn("t0ken", shown)
        # without a header or a token there is nothing to hide, and the words help
        given, shown = self.refused("--concurency", "8")
        self.assertIn("unrecognized arguments: --concurency 8", shown)

    def test_a_credential_is_sent_but_not_recorded(self):
        sent = {"Authorization": "Basic c2VjcmV0", "Cookie": "id=s3cret-cookie", "Proxy-Authorization": "Basic cHJveHk=",
                "X-Api-Key": "s3cret-key", "X-Auth-Token": "s3cret-token", "mu-session-id": "http://sessions/s3cret-id",
                "X-Hub-Signature": "s3cret-signature", "X-Password": "s3cret-password"}
        scoping = {"mu-auth-sudo": "true", "mu-auth-allowed-groups": '[{"name":"public","variables":[]}]',
                   "X-Trace": "kept"}
        options = [part for name, value in {**sent, **scoping}.items() for part in ("--header", f"{name}: {value}")]
        report, meta, text, log, _ = self.replay(*options)
        self.assertEqual(len(log), 4)
        for _, headers in log:
            for name, value in {**sent, **scoping}.items():
                self.assertEqual(headers.get(name.lower()), value)
        self.assertEqual(meta["headers"], [f"{name}: (not recorded)" for name in sent]
                         + [f"{name}: {value}" for name, value in scoping.items()])
        for value in sent.values():
            self.assertNotIn(value, text + report)
        self.assertNotIn("s3cret", text + report)

    def test_the_access_token_is_recorded_without_its_value(self):
        report, meta, text, log, _ = self.replay("--access-token", "s3cret", "--header", "mu-auth-sudo: true")
        self.assertTrue(all(headers.get("authorization") == "Bearer s3cret" for _, headers in log))
        self.assertEqual(meta["headers"], ["Authorization: (not recorded)", "mu-auth-sudo: true"])
        self.assertIn("Headers sent  : Authorization: (not recorded); mu-auth-sudo: true", report)
        self.assertNotIn("s3cret", text + report)
        report, meta, _, _, _ = self.replay("--access-token", "s3cret")
        self.assertEqual(meta["headers"], ["Authorization: (not recorded)"])
        self.assertIn("Headers sent  : Authorization: (not recorded)", report)

    def test_white_space_around_the_access_token_is_not_sent(self):
        # "$(cat file)" on a file with Windows line ends leaves a carriage return
        for mode in ([], ["--keep-alive"]):
            with self.subTest(mode=mode):
                _, _, _, log, _ = self.replay("--access-token", " s3cret\r", *mode)
                self.assertEqual(len(log), 4)
                self.assertTrue(all(headers.get("authorization") == "Bearer s3cret" for _, headers in log))

    def test_a_redirect_is_not_followed(self):
        # urllib would send a GET with every header to the other host, and the replay would record its answer
        for code in (301, 302, 303, 307, 308):
            for mode in ([], ["--keep-alive"]):
                with self.subTest(code=code, mode=mode):
                    Redirector.code, Redirector.check_ok = code, False
                    with self.assertRaises(SystemExit) as caught:
                        self.replay("--access-token", "s3cret", "--header", "Cookie: id=s3cret", *mode,
                                    target=self.redirector)
                    self.assertIn("Cannot reach SPARQL endpoint " + self.redirector, str(caught.exception.code))
                    self.assertIn("a redirect to %s, not followed" % Redirector.location, str(caught.exception.code))
                    self.assertEqual(HeaderStore.log, [])
                    Redirector.check_ok = True
                    _, _, text, log, _ = self.replay("--access-token", "s3cret", "--header", "Cookie: id=s3cret",
                                                     *mode, target=self.redirector)
                    records = [json.loads(line) for line in text.splitlines()[1:]]
                    self.assertEqual([(r["status"], r["error_class"]) for r in records], [(code, "redirect")] * 3)
                    for record in records:
                        self.assertIn("a redirect to %s, not followed" % Redirector.location, record["error"])
                    self.assertEqual(log, [])

    def test_compare_results_notes_different_headers(self):
        sudo = self.replay("--header", "mu-auth-sudo: true", "--header", "X-Trace: a", name="sudo")[4]
        # the same headers in another order, a name in another case: the same requests
        reordered = self.replay("--header", "x-trace: a", "--header", "Mu-Auth-Sudo: true", name="reordered")[4]
        other_value = self.replay("--header", "mu-auth-sudo: false", "--header", "X-Trace: a", name="other")[4]
        other_case = self.replay("--header", "mu-auth-sudo: true", "--header", "X-Trace: A", name="case")[4]
        plain = self.replay(name="plain")[4]
        token = self.replay("--access-token", "s3cret", name="token")[4]
        bearer = self.replay("--header", "Authorization: Bearer s3cret", name="bearer")[4]
        long = self.replay("--header", "X-Long: " + "v" * 200, name="long")[4]
        note = "Note      : the two replays sent different headers "
        for files, expected in (((sudo, plain), "(baseline: mu-auth-sudo: true; X-Trace: a; candidate: none)"),
                                ((plain, token), "(baseline: none; candidate: Authorization: (not recorded))"),
                                ((sudo, other_value), "(baseline: mu-auth-sudo: true; X-Trace: a; "
                                                      "candidate: mu-auth-sudo: false; X-Trace: a)"),
                                ((sudo, other_case), "(baseline: mu-auth-sudo: true; X-Trace: a; "
                                                     "candidate: mu-auth-sudo: true; X-Trace: A)"),
                                ((plain, long), "(baseline: none; candidate: X-Long: " + "v" * 111 + "…)"),
                                ((sudo, sudo), None), ((sudo, reordered), None), ((token, bearer), None)):
            with self.subTest(files=[os.path.basename(path) for path in files]):
                report = self.compare(*files)
                if expected:
                    self.assertIn(note + expected, report)
                else:
                    self.assertNotIn("sent different headers", report)
                    self.assertNotIn("replay sent headers", report)
        self.assertNotIn("v" * 112, self.compare(plain, long))

    def test_compare_results_reads_a_file_that_does_not_record_its_headers(self):
        # as written before the headers were recorded: what that replay sent is not known
        plain = self.replay(name="plain")[4]
        token = self.replay("--access-token", "s3cret", name="token")[4]
        old = os.path.join(self.folder.name, "%s.old.results.jsonl" % self.id())
        with open(token, encoding="utf-8") as handle:
            lines = handle.read().splitlines()
        meta = json.loads(lines[0])
        del meta["_meta"]["headers"]
        with open(old, "w", encoding="utf-8") as handle:
            handle.write("\n".join([json.dumps(meta)] + lines[1:]) + "\n")
        report = self.compare(old, token)
        self.assertIn("Note      : the candidate replay sent headers (Authorization: (not recorded)); the other file "
                      "does not record what its replay sent.", report)
        self.assertNotIn("different headers", report)
        self.assertIn("Note      : the baseline replay sent headers (Authorization: (not recorded)); the other file",
                      self.compare(token, old))
        for files in ((old, plain), (plain, old), (old, old)):
            report = self.compare(*files)
            self.assertNotIn("sent different headers", report)
            self.assertNotIn("replay sent headers", report)


class LimitStore(http.server.BaseHTTPRequestHandler):
    """A SPARQL endpoint that keeps connections open and notes the form fields
    of every request. Words in the text of a request decide its answer:
    rowsN (N rows instead of one), maxrowsN (the header X-SPARQL-MaxRows: N),
    streamN (the header X-SPARQL-MaxRows-Limit: N), badlimit (X-SPARQL-MaxRows
    with a value that is no number), refuse500 (HTTP 500)."""
    protocol_version = "HTTP/1.1"
    log = []  # (text, {every other form field: its value})
    lock = threading.Lock()

    def log_message(self, *args):
        pass

    def do_POST(self):
        fields = urllib.parse.parse_qs(self.rfile.read(int(self.headers.get("Content-Length", 0))).decode(),
                                       keep_blank_values=True)
        kind = "query" if "query" in fields else "update"
        text = fields[kind][0]
        with self.lock:
            self.log.append((text, {name: values[0] for name, values in fields.items() if name != kind}))
        words = dict(re.findall(r"\b(rows|maxrows|stream)(\d+)\b", text))
        status = 500 if "refuse500" in text else 200
        body = b"" if kind == "update" else select([{"x": lit(str(number))} for number in range(int(words.get("rows", 1)))])
        self.send_response(status)
        self.send_header("Content-Type", JSON)
        if "maxrows" in words:
            self.send_header("X-SPARQL-MaxRows", words["maxrows"])
        if "stream" in words:
            self.send_header("X-SPARQL-MaxRows-Limit", words["stream"])
        if "badlimit" in text:
            self.send_header("X-SPARQL-MaxRows", "many")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class LimitStoreCase(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        server = QuietServer(("127.0.0.1", 0), LimitStore)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        cls.addClassCleanup(server.server_close)
        cls.addClassCleanup(server.shutdown)
        cls.target = "http://127.0.0.1:%d/sparql" % server.server_address[1]

    def replay(self, texts, *options, name="run"):
        """Replays the texts as requests r1, r2, ...; returns (report, the _meta of the results file, its records
        by id, what the store noted for each text, the path of the results file)."""
        listing = os.path.join(self.folder.name, "%s.%s.list.jsonl" % (self.id(), name))
        results = os.path.join(self.folder.name, "%s.%s.results.jsonl" % (self.id(), name))
        with open(listing, "w", encoding="utf-8") as handle:
            for number, text in enumerate(texts, 1):
                handle.write(json.dumps({"_id": "r%d" % number, "sparql": text}) + "\n")
        LimitStore.log.clear()
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", self.target,
                                             "--results-file", results, *options]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        with open(results, encoding="utf-8") as handle:
            lines = [json.loads(line) for line in handle]
        return (output.getvalue(), lines[0]["_meta"], {line["_id"]: line for line in lines[1:]},
                dict(LimitStore.log), results)

    def compare(self, baseline, candidate, *options):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["compare_results.py", baseline, candidate, *options]), \
                contextlib.redirect_stdout(output):
            compare_results.main()
        return output.getvalue()


MODES = ([], ["--keep-alive"], ["--concurrency", "2"], ["--concurrency", "2", "--keep-alive"])


class AllGraphs(LimitStoreCase):
    """--union-default-graph: Oxigraph's parameter goes with the requests that name no graphs, and with no other."""
    READ, UPDATE = scope.UNION_READ, scope.UNION_UPDATE

    def test_which_requests_get_the_parameter(self):
        prologue = "BASE <http://ex/> PREFIX ex: <http://ex/> "
        for text, update, expected in (
                ("SELECT ?s WHERE { ?s ?p ?o }", False, (self.READ, None)),
                (prologue + "ASK { ?s ?p ?o }", False, (self.READ, None)),
                ("CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o }", False, (self.READ, None)),
                ("DESCRIBE <http://ex/a>", False, (self.READ, None)),
                ("SELECT ?g WHERE { GRAPH ?g { ?s ?p ?o } }", False, (self.READ, None)),
                ("SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o }", False, (None, None)),
                ("select ?s from <http://g/1> from <http://g/2> where { ?s ?p ?o }", False, (None, None)),
                ("SELECT ?s FROM NAMED <http://g/1> WHERE { GRAPH ?g { ?s ?p ?o } }", False, (None, None)),
                (prologue + "ASK FROM ex:g { ?s ?p ?o }", False, (None, None)),
                ("CONSTRUCT { ?s ?p ?o } FROM <http://g/1> WHERE { ?s ?p ?o }", False, (None, None)),
                ("DESCRIBE ?s FROM <http://g/1> WHERE { ?s ?p ?o }", False, (None, None)),
                # an update reads through its WHERE only
                ("INSERT DATA { GRAPH <http://g/1> { <http://ex/s> <http://ex/p> 1 } }", True, (None, None)),
                ("DELETE DATA { GRAPH <http://g/1> { <http://ex/s> <http://ex/p> 1 } }", True, (None, None)),
                ("CLEAR GRAPH <http://g/1>", True, (None, None)),
                ("COPY <http://g/1> TO <http://g/2>", True, (None, None)),
                ("INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o }", True, (self.UPDATE, None)),
                ("DELETE WHERE { GRAPH <http://g/1> { ?s ?p ?o } }", True, (self.UPDATE, None)),
                (prologue + "DELETE { GRAPH ?g { ?s ?p ?o } } WHERE { ?s a ex:T . GRAPH ?g { ?s ?p ?o } }", True,
                 (self.UPDATE, None)),
                ("WITH <http://g/1> DELETE { ?s ?p ?o } INSERT { ?s ?p 1 } WHERE { ?s ?p ?o }", True, (None, None)),
                ("DELETE { ?s ?p ?o } USING <http://g/1> WHERE { ?s ?p ?o }", True, (None, None)),
                ("INSERT { GRAPH <http://g/2> { ?s ?p ?o } } USING NAMED <http://g/1> WHERE { GRAPH ?g { ?s ?p ?o } }", True,
                 (None, None)),
                # several operations in one request
                ("INSERT DATA { GRAPH <http://g/1> { <http://ex/s> <http://ex/p> 1 } } ; "
                 "INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o }", True, (self.UPDATE, None)),
                ("WITH <http://g/1> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o } ; "
                 "INSERT DATA { GRAPH <http://g/2> { <http://ex/s> <http://ex/p> 1 } }", True, (None, None)),
                ("WITH <http://g/1> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o } ; "
                 "DELETE { ?s ?p ?o } USING <http://g/2> WHERE { ?s ?p ?o }", True, (None, None)),
                ("WITH <http://g/1> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o } ; "
                 "INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o }", True, (None, scope.MIXED)),
                ("INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o } ;\n"
                 "PREFIX ex: <http://ex/> DELETE { ?s ?p ?o } USING ex:g WHERE { ?s ?p ?o }", True, (None, scope.MIXED)),
                # a ; at the end starts no operation
                ("INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o } ;", True, (self.UPDATE, None)),
                ("WITH <http://g/1> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o } ; ", True, (None, None)),
                ("DELETE WHERE { ?s ?p ?o }", True, (self.UPDATE, None)),
                # operations that read no pattern
                ("LOAD <http://ex/file> INTO GRAPH <http://g/1>", True, (None, None)),
                ("DROP SILENT GRAPH <http://g/1> ; CREATE GRAPH <http://g/2>", True, (None, None)),
                ("ADD <http://g/1> TO <http://g/2> ; MOVE <http://g/2> TO <http://g/3>", True, (None, None)),
                ("DROP GRAPH <http://g/1> ; INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o }", True,
                 (self.UPDATE, None)),
                # a name may hold a middle dot
                (prologue + "SELECT ?o WHERE { ex:a\u00b7b ex:p ?o }", False, (self.READ, None)),
                (prologue + "SELECT ?o FROM ex:g\u00b7h WHERE { ex:a\u00b7b ex:p ?o }", False, (None, None)),
        ):
            with self.subTest(text=text):
                self.assertEqual(scope.union_parameter(text, update=update), expected)

    def test_a_keyword_only_counts_where_a_clause_can_stand(self):
        for text, update, expected in (
                # in a comment, a string, an IRI, a variable or a prefixed name: not a clause
                ("# FROM <http://g/1>\nSELECT ?s WHERE { ?s ?p ?o }", False, self.READ),
                ("SELECT ?s WHERE { ?s ?p \"FROM <http://g/1>\" }", False, self.READ),
                ("SELECT ?from WHERE { ?from <http://ex/from> from:from }", False, self.READ),
                ("SELECT (\"from\" AS ?x) (<http://ex/from> AS ?y) WHERE { ?s ?p ?o }", False, self.READ),
                ("PREFIX from: <http://ex/> SELECT (from:f(?s) AS ?x) WHERE { ?s ?p ?o }", False, self.READ),
                ("PREFIX with: <http://ex/> PREFIX using: <http://ex/> "
                 "INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o }", True, self.UPDATE),
                ("PREFIX where: <http://ex/> INSERT DATA { GRAPH <http://g/2> { where:s where:p 1 } }", True, None),
                # inside braces nothing counts: these two are no valid SPARQL, and name no graphs where they could
                ("SELECT ?s WHERE { { SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o } } }", False, self.READ),
                ("INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { { SELECT ?s WITH USING WHERE { ?s ?p ?o } } }", True,
                 self.UPDATE),
                ("SELECT ?s WHERE { { SELECT ?s WHERE { ?s ?p ?o } } }", False, self.READ),
                # a ; inside braces ends no operation
                ("WITH <http://g/1> DELETE { ?s <http://ex/p> ?o ; <http://ex/q> ?r } "
                 "WHERE { ?s <http://ex/p> ?o ; <http://ex/q> ?r }", True, None),
                # a query is one operation, whatever stands in it
                ("SELECT ?s WHERE { ?s ?p ?o } ; SELECT ?t FROM <http://g/1> WHERE { ?t ?p ?o }", False, None),
                ("SELECT ?s\nFROM<http://g/1>WHERE{?s ?p ?o}", False, None),
                ("SELECT ?s #c\n FrOm <http://g/1> { ?s ?p ?o }", False, None),
                ("INSERT DATA { GRAPH <http://g/1> { <http://ex/s> <http://ex/p> 'using with where ; from' } }", True, None),
                ("INSERT DATA { GRAPH <http://g/1> { <http://ex/with> <http://ex/using> <http://ex/where> ; "
                 "<http://ex/p> 1 } }", True, None),
                ("INSERT { GRAPH <http://g/2> { ?s ?p 'WITH <http://g/1>' } } WHERE { ?s ?p ?o }", True, self.UPDATE),
                ("# WITH <http://g/1>\nINSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p ?o }", True, self.UPDATE),
                ("with <http://g/1> insert { ?s ?p 1 } where { ?s ?p ?o }", True, None),
        ):
            with self.subTest(text=text):
                self.assertEqual(scope.union_parameter(text, update=update), (expected, None))

    def test_a_text_that_cannot_be_read_gets_a_note_and_no_parameter(self):
        for text, update in (("SELECT ?s WHERE { ?s ?p \"no end }", False),
                             ("INSERT { GRAPH <http://g/2> { ?s ?p ?o } } WHERE { ?s ?p 'no end }", True)):
            parameter, note = scope.union_parameter(text, update=update)
            self.assertIsNone(parameter)
            self.assertTrue(note.startswith("unsupported: "), note)

    TEXTS = ["SELECT ?s WHERE { ?s ?p 1 }",                                             # r1
             "SELECT ?s FROM <http://g/1> WHERE { ?s ?p 2 }",                           # r2
             "ASK { ?s ?p 3 }",                                                         # r3
             "SELECT ?s FROM NAMED <http://g/1> WHERE { GRAPH ?g { ?s ?p 4 } }",        # r4
             "INSERT DATA { GRAPH <http://g/1> { <http://ex/s> <http://ex/p> 5 } }",    # r5
             "INSERT { GRAPH <http://g/2> { ?s ?p 6 } } WHERE { ?s ?p 6 }",             # r6
             "WITH <http://g/1> DELETE { ?s ?p 7 } WHERE { ?s ?p 7 }",                  # r7
             "WITH <http://g/1> DELETE { ?s ?p 8 } WHERE { ?s ?p 8 } ; "
             "INSERT { GRAPH <http://g/2> { ?s ?p 8 } } WHERE { ?s ?p 8 }",             # r8
             "DEFINE sql:log-enable 3 SELECT ?s WHERE { ?s ?p 9 }",                     # r9, of an unknown kind
             "SELECT ?s WHERE { ?s ?p \"10, no end }"]                                  # r10
    CHECK = "SELECT * WHERE {} LIMIT 1"

    def test_the_replay_sends_it_with_the_requests_that_name_no_graphs(self):
        with_parameter = {"r1": self.READ, "r3": self.READ, "r6": self.UPDATE, "r9": self.READ}
        for mode in MODES:
            with self.subTest(mode=mode):
                report, meta, records, noted, _ = self.replay(self.TEXTS, "--union-default-graph", *mode)
                self.assertEqual(len(noted), len(self.TEXTS) + 1)  # and the check of the endpoint
                self.assertEqual(noted[self.CHECK], {})
                for number, text in enumerate(self.TEXTS, 1):
                    key = "r%d" % number
                    expected = {with_parameter[key]: "true"} if key in with_parameter else {}
                    self.assertEqual(noted[text], expected, key)
                    self.assertEqual(records[key].get("union"), True if key in with_parameter else None, key)
                self.assertEqual(records["r8"]["union_note"], scope.MIXED)
                self.assertTrue(records["r10"]["union_note"].startswith("unsupported: "))
                self.assertEqual([key for key, record in records.items() if "union_note" in record], ["r8", "r10"])
                self.assertIs(meta["union_default_graph"], True)
                self.assertIn("All graphs    : union-default-graph sent with 3 requests that have no FROM, "
                              "using-union-graph with 1 update that has a WHERE and no USING or WITH", report)
                self.assertIn("1 request went out without it and may read nothing: " + scope.MIXED, report)
                self.assertIn("1 request went out without it and may read nothing: unsupported: ", report)

    def test_without_the_option_no_request_carries_it(self):
        report, meta, records, noted, _ = self.replay(self.TEXTS)
        self.assertEqual(len(noted), len(self.TEXTS) + 1)
        self.assertEqual(set(map(json.dumps, noted.values())), {"{}"})
        self.assertIs(meta["union_default_graph"], False)
        self.assertFalse(any("union" in record or "union_note" in record for record in records.values()))
        self.assertNotIn("All graphs", report)
        self.assertNotIn("Scope rewrite", report)
        self.assertNotIn("Scope check", report)

    def test_a_read_that_is_rewritten_goes_out_without_it(self):
        # the captured text has a FROM list; what goes out names a graph for every pattern instead
        report, _, records, noted, _ = self.replay(self.TEXTS[:2], "--union-default-graph", "--scope-encoding", "filter")
        self.assertEqual(records["r2"]["scope"], "rewritten")
        rewritten = [text for text in noted if "?__g" in text]
        self.assertEqual(len(rewritten), 1)
        self.assertEqual(noted[rewritten[0]], {})
        self.assertNotIn("union", records["r2"])
        self.assertEqual(noted[self.TEXTS[0]], {self.READ: "true"})
        self.assertIn("Scope rewrite : ", report)
        self.assertNotIn("Scope check", report)

    def test_a_read_with_a_padded_scope_goes_out_without_it(self):
        report, _, records, noted, _ = self.replay(self.TEXTS[:2], "--union-default-graph", "--pad-scope", "2")
        padded = [text for text in noted if text.count("FROM <") == 3]
        self.assertEqual(len(padded), 1)
        self.assertEqual(noted[padded[0]], {})
        self.assertIs(records["r2"]["padded"], True)
        self.assertNotIn("union", records["r2"])
        self.assertEqual(noted[self.TEXTS[0]], {self.READ: "true"})  # no FROM list to pad
        self.assertIn("union-default-graph sent with 1 request that has no FROM, "
                      "using-union-graph with 0 updates that have a WHERE", report)

    def test_deciding_is_not_in_the_wall_time(self):
        decide = scope.union_parameter

        def slow(*arguments, **options):
            time.sleep(0.5)
            return decide(*arguments, **options)
        with mock.patch.object(scope, "union_parameter", side_effect=slow):
            report, _, records, _, _ = self.replay(self.TEXTS[:2], "--union-default-graph")
        seconds = {name: float(value) for name, value in re.findall(r"(Wall time|Scope check) +: ([\d.]+) s", report)}
        self.assertGreaterEqual(seconds["Scope check"], 1.0)  # two requests
        self.assertLess(seconds["Wall time"], 0.9)  # less than the two decisions took
        self.assertLess(max(record["duration_ms"] for record in records.values()), 450)  # less than one
        self.assertNotIn("Scope rewrite", report)  # nothing was rewritten

    def test_compare_results_names_the_replay_and_an_update_that_went_without_it(self):
        plain = self.replay(self.TEXTS[:8], name="plain")[4]
        union = self.replay(self.TEXTS[:8], "--union-default-graph", name="union")[4]
        report = self.compare(plain, union)
        self.assertIn("requests that name no graphs sent with Oxigraph's parameter to read all graphs)", report)
        self.assertEqual(report.count("Oxigraph's parameter to read all graphs"), 1)  # the candidate only
        self.assertIn("State: update #8 (r8) went to the candidate store without the parameter that makes Oxigraph "
                      "read all graphs (%s), so it can have changed something else there than on the other store. "
                      "From there on the two stores may hold different data;" % scope.MIXED, report)
        report = self.compare(union, plain)
        self.assertIn("State: update #8 (r8) went to the baseline store without the parameter", report)
        self.assertNotIn("State: update", self.compare(plain, plain))
        # both replays sent it so: no store is singled out
        report = self.compare(union, union)
        self.assertIn("State: update #8 (r8) went to both stores without the parameter that makes Oxigraph read all "
                      "graphs (%s). When only one of the two is an Oxigraph, it can have changed something else "
                      "there. From there on the two stores may hold different data;" % scope.MIXED, report)
        self.assertNotIn("the baseline store", report)
        records, meta = compare_results.load(union)
        result = compare_results.compare(records, records, meta, meta)
        self.assertEqual((result["state_doubt"]["seq"], result["state_doubt"]["sides"]), (8, ["baseline", "candidate"]))
        self.assertIsNone(result["state_divergence"])
        # the first such update is the one named
        twice = collections.OrderedDict(records, u9=dict(records["r8"], _id="u9", seq=9))
        self.assertEqual(compare_results.compare(twice, twice, meta, meta)["state_doubt"]["seq"], 8)
        plain_records, plain_meta = compare_results.load(plain)
        result = compare_results.compare(plain_records, records, plain_meta, meta)
        self.assertEqual(result["state_doubt"]["sides"], ["candidate"])

    def test_an_update_that_failed_on_one_side_is_named_whatever_went_before(self):
        union = self.replay(self.TEXTS[:8], "--union-default-graph", name="union")[4]
        records, meta = compare_results.load(union)

        def broken(key):
            return dict(records, **{key: dict(records[key], status=400, error="refused", error_class="rejected")})

        def different(key):  # a read that differs after it
            return dict(records[key], kind="select", **signature([{"x": lit("other")}]))
        # before the update that went without the parameter: the stores differ from there, the doubt adds nothing
        result = compare_results.compare(records, broken("r6"), meta, meta)
        self.assertEqual(result["state_divergence"]["seq"], 6)
        self.assertIsNone(result["state_doubt"])
        # after it: both are named, and each counts the differing reads that follow it
        later = collections.OrderedDict(records)
        later["r9"] = dict(records["r1"], _id="r9", seq=9)       # a read between the two
        later["u10"] = dict(records["r5"], _id="u10", seq=10)    # an update that fails on one side
        later["r11"] = dict(records["r1"], _id="r11", seq=11)    # a read after it
        other = collections.OrderedDict(later, r9=dict(different("r1"), _id="r9", seq=9),
                                        r11=dict(different("r1"), _id="r11", seq=11))
        # without a failed update: the doubt alone explains what may be explained
        result = compare_results.compare(later, other, meta, meta)
        self.assertEqual((result["state_doubt"]["seq"], result["state_divergence"]), (8, None))
        self.assertEqual((result["different_after_doubt"], result["different_after_divergence"]), (2, 0))
        first, second = os.path.join(self.folder.name, "later.jsonl"), os.path.join(self.folder.name, "other.jsonl")

        def report():
            for path, side in ((first, later), (second, other)):
                with open(path, "w", encoding="utf-8") as handle:
                    handle.write("".join(json.dumps(record) + "\n" for record in side.values()))
            return self.compare(first, second)
        text = report()
        self.assertIn("  2 of the 2 differing reads come after it and may be a consequence.", text)
        self.assertEqual(text.count("State:"), 1)
        other["u10"] = dict(later["u10"], status=400, error="refused", error_class="rejected")
        result = compare_results.compare(later, other, meta, meta)
        self.assertEqual((result["state_doubt"]["seq"], result["state_divergence"]["seq"]), (8, 10))
        self.assertEqual(result["state_divergence"]["cause"], compare_results.FAILED_CANDIDATE)
        self.assertEqual((result["different_after_doubt"], result["different_after_divergence"]), (2, 1))
        text = report()
        self.assertIn("State: update #8 (r8) went to both stores without the parameter", text)
        self.assertIn("  2 of the 2 differing reads come after it and may be a consequence.", text)
        self.assertIn("State: update #10 (u10) failed on candidate only. From there on the two stores hold different "
                      "data;\n  1 of the 2 differing reads come after it and may be a consequence.", text)
        self.assertLess(text.index("State: update #8"), text.index("State: update #10"))
        self.assertEqual(text.count("State:"), 2)


class RowLimits(LimitStoreCase):
    """The row limit a store names with an answer: kept in the record, and weighed when two answers differ."""

    def test_an_answer_is_at_the_limit_its_store_named(self):
        for record, expected in (
                ({"rows": 20, "max_rows": 20}, 20),
                ({"max_rows": 20}, 20),  # --no-answer-check: the header only comes with that many rows
                ({"rows": 20, "max_rows_limit": 20}, 20),
                ({"rows": 5, "max_rows_limit": 20}, None),
                ({"max_rows_limit": 20}, None),
                ({"rows": 15, "max_rows": 15, "max_rows_limit": 10000}, 15),
                ({"rows": 20}, None), ({}, None), ({"rows": 20, "max_rows": None}, None),
                ({"rows": 20, "max_rows": "20"}, None),
                # a LIMIT of the query itself that is no higher: the store's limit left nothing out
                ({"rows": 20, "max_rows": 20, "sparql": "SELECT ?x WHERE { ?s ?p ?x } LIMIT 20"}, None),
                ({"rows": 20, "max_rows": 20, "sparql": "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x LIMIT 20"}, None),
                ({"max_rows": 20, "sparql": "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x LIMIT 20 OFFSET 40"}, None),
                ({"rows": 20, "max_rows_limit": 20, "sparql": "SELECT ?x WHERE { ?s ?p ?x } LIMIT 10"}, None),
                ({"rows": 20, "max_rows": 20, "sparql": "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x LIMIT 21"}, 20),
                ({"rows": 20, "max_rows": 20, "sparql": "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x OFFSET 5"}, 20),
                ({"rows": 20, "max_rows": 20, "sparql": "SELECT ?x WHERE { { SELECT ?x WHERE { ?s ?p ?x } LIMIT 5 } }"}, 20),
                ({"rows": 20, "max_rows": 20, "sparql": "SELECT ?x WHERE { ?s ?p 'LIMIT 20' } # LIMIT 20"}, 20),
                # with a row limit of 1 the header also comes with answers that are not cut
                ({"answer": "boolean", "boolean": True, "max_rows": 1}, None),
                ({"answer": "triples", "rows": 50, "max_rows": 1}, None),
                ({"answer": "triples", "rows": 1, "max_rows": 1}, None),
                ({"answer": "rows", "rows": 1, "max_rows": 1}, 1),
                ({"answer": "rows", "rows": 50, "max_rows": 1}, None)):  # the header is not about these rows
            self.assertEqual(answers.at_row_limit(record), expected, record)

    def test_headers_that_name_a_row_limit(self):
        def limits(*pairs):
            message = http.client.HTTPMessage()
            for name, value in pairs:
                message[name] = value
            return replay_sparql.row_limits(message)
        self.assertEqual(limits(("Content-Type", JSON)), {})
        self.assertEqual(limits(("X-SPARQL-MaxRows", "20")), {"max_rows": 20})
        self.assertEqual(limits(("x-sparql-maxrows", " 1000000 ")), {"max_rows": 1000000})
        self.assertEqual(limits(("X-SPARQL-MaxRows-Limit", "10000")), {"max_rows_limit": 10000})
        self.assertEqual(limits(("X-SPARQL-MaxRows", "15"), ("X-SPARQL-MaxRows-Limit", "10000")),
                         {"max_rows": 15, "max_rows_limit": 10000})
        for value in ("", "many", "-1", "1.5", "²", "0", "000", "9" * 19, "9" * 5000):
            self.assertEqual(limits(("X-SPARQL-MaxRows", value)), {}, value[:20])
        self.assertEqual(limits(("X-SPARQL-MaxRows", "9" * 18)), {"max_rows": 10 ** 18 - 1})

    TEXTS = ["SELECT ?x WHERE { ?x <http://ex/rows20> <http://ex/maxrows20> }",   # r1: at the limit
             "SELECT ?x WHERE { ?x <http://ex/rows5> 2 }",                        # r2: says nothing
             "SELECT ?x WHERE { ?x <http://ex/rows20> <http://ex/stream20> }",    # r3: at the limit of a stream
             "SELECT ?x WHERE { ?x <http://ex/rows5> <http://ex/stream20> }",     # r4: a stream below its limit
             "SELECT ?x WHERE { ?x <http://ex/rows3> <http://ex/badlimit> }",     # r5
             "SELECT ?x WHERE { ?x <http://ex/refuse500> <http://ex/maxrows20> }",  # r6: an error with the header
             "SELECT ?x WHERE { ?x <http://ex/rows15> <http://ex/maxrows15> }",   # r7: at another limit
             "INSERT DATA { <http://ex/s> <http://ex/p> 8 }"]                     # r8

    def test_the_record_keeps_the_row_limit_the_store_named(self):
        for mode in MODES:
            with self.subTest(mode=mode):
                report, _, records, _, _ = self.replay(self.TEXTS, *mode)
                kept = {key: {name: record[name] for name in ("max_rows", "max_rows_limit") if name in record}
                        for key, record in records.items()}
                self.assertEqual(kept, {"r1": {"max_rows": 20}, "r2": {}, "r3": {"max_rows_limit": 20},
                                        "r4": {"max_rows_limit": 20}, "r5": {}, "r6": {}, "r7": {"max_rows": 15},
                                        "r8": {}})
                self.assertEqual((records["r6"]["status"], records["r6"]["error_class"]), (500, "server-error"))
                self.assertIn("  at a row limit : 3 may be cut short (1 at the store's limit of 15 rows, "
                              "2 at the store's limit of 20 rows)", report)
                self.assertEqual(report.count("at a row limit"), 1)  # not under UPDATE

    def test_without_the_answer_check_the_header_alone_tells(self):
        report, _, records, _, _ = self.replay(self.TEXTS, "--no-answer-check")
        self.assertNotIn("rows", records["r1"])
        self.assertEqual((records["r1"]["max_rows"], records["r3"]["max_rows_limit"]), (20, 20))
        # of a stream only the limit is known, not whether the answer reached it
        self.assertIn("  at a row limit : 2 may be cut short (1 at the store's limit of 15 rows, "
                      "1 at the store's limit of 20 rows)", report)

    def test_no_line_when_no_answer_is_at_a_limit(self):
        report, _, _, _, _ = self.replay(self.TEXTS[1:2] + self.TEXTS[3:6])
        self.assertNotIn("at a row limit", report)

    def test_a_query_with_a_limit_that_is_no_higher_is_not_counted(self):
        texts = [self.TEXTS[0] + " ORDER BY ?x LIMIT 20",   # r1: the header comes, and nothing was left out
                 self.TEXTS[0] + " LIMIT 20",                # r2
                 self.TEXTS[0] + " ORDER BY ?x LIMIT 30",    # r3: cut by the store
                 self.TEXTS[0] + " ORDER BY ?x"]             # r4
        report, _, records, _, results = self.replay(texts)
        self.assertEqual([record.get("max_rows") for record in records.values()], [20] * 4)
        self.assertIn("  at a row limit : 2 may be cut short (2 at the store's limit of 20 rows)", report)
        compared = self.compare(results, results, "--json", os.path.join(self.folder.name, "limit.json"))
        self.assertIn("Row limit: 2 answers of the baseline have as many rows", compared)
        with open(os.path.join(self.folder.name, "limit.json"), encoding="utf-8") as handle:
            self.assertEqual(json.load(handle)["candidate_row_limits"], {"20": 2})

    def record(self, values, _id="a", **extra):
        record = {"seq": 1, "_id": _id, "kind": "select", "status": 200, "error": None, "error_class": None,
                  "sparql": "SELECT ?x WHERE { ?s ?p ?x }", "duration_ms": 1.0}
        record.update(signature([{"x": lit(str(value))} for value in values]))
        record.update(extra)
        return record

    def test_a_difference_at_a_row_limit_is_not_comparable(self):
        verdict = compare_results.verdict
        cut = self.record(range(20), max_rows=20)
        whole = self.record(range(50))
        self.assertEqual(verdict(cut, whole), compare_results.ROW_LIMIT)
        self.assertEqual(verdict(whole, cut), compare_results.ROW_LIMIT)
        self.assertEqual(verdict(self.record(range(20), max_rows_limit=20), whole), compare_results.ROW_LIMIT)
        # a longer answer cannot be checked against the cut one: with other rows the verdict is the same
        self.assertEqual(verdict(cut, self.record(range(100, 150))), compare_results.ROW_LIMIT)
        self.assertEqual(verdict(cut, self.record(range(100, 121))), compare_results.ROW_LIMIT)
        # both cut, at the same limit or at another: which rows a store keeps is up to the store
        self.assertEqual(verdict(cut, self.record(range(30, 50), max_rows=20)), compare_results.ROW_LIMIT)
        self.assertEqual(verdict(cut, self.record(range(30, 50), max_rows_limit=20)), compare_results.ROW_LIMIT)
        self.assertEqual(verdict(cut, self.record(range(15), max_rows=15)), compare_results.ROW_LIMIT)
        self.assertEqual(verdict(self.record(range(15), max_rows=15), cut), compare_results.ROW_LIMIT)
        # the same answer is the same answer, limit or not
        self.assertEqual(verdict(cut, self.record(range(20))), compare_results.IDENTICAL)
        self.assertEqual(verdict(cut, dict(cut)), compare_results.IDENTICAL)

    def test_an_answer_that_is_not_longer_than_the_cut_one_is_a_difference(self):
        # a cut answer holds rows of the whole one: the whole one has more distinct rows, or the same ones
        verdict = compare_results.verdict
        cut = self.record(range(20), max_rows=20)
        self.assertEqual(verdict(cut, self.record(range(17))), compare_results.DIFFERENT)
        self.assertEqual(verdict(self.record(range(17)), cut), compare_results.DIFFERENT)
        self.assertEqual(verdict(cut, self.record([])), compare_results.DIFFERENT)
        self.assertEqual(verdict(cut, self.record(range(100, 120))), compare_results.DIFFERENT)
        self.assertEqual(verdict(self.record(range(100, 120)), cut), compare_results.DIFFERENT)
        # counted in distinct rows: the other store may return a row once where this one repeats it
        repeated = self.record(list(range(10)) * 2, max_rows=20)
        self.assertEqual(verdict(repeated, self.record(range(12))), compare_results.ROW_LIMIT)
        self.assertEqual(verdict(repeated, self.record(range(10))), compare_results.DUPLICATES)
        self.assertEqual(verdict(repeated, self.record(range(100, 110))), compare_results.DIFFERENT)
        self.assertEqual(verdict(repeated, self.record(range(9))), compare_results.DIFFERENT)
        # a stream that stayed below its limit was not cut
        self.assertEqual(verdict(self.record(range(5), max_rows_limit=20), self.record(range(7))),
                         compare_results.DIFFERENT)

    def test_at_a_row_limit_and_the_query_has_a_limit_of_its_own(self):
        verdict = compare_results.verdict

        def pair(text, other, **limit):
            """The verdict on an answer of 20 rows at the store's limit of 20 and another answer, both ways."""
            cut = self.record(range(20), sparql=text, **(limit or {"max_rows": 20}))
            there = verdict(cut, self.record(other, sparql=text))
            self.assertEqual(verdict(self.record(other, sparql=text), cut), there)
            return there
        thirty = "SELECT ?x WHERE { ?s ?p ?x } LIMIT 30"
        # the other store returned its 30: any 30 of what it has, so fewer distinct rows prove nothing
        self.assertEqual(pair(thirty, list(range(100, 115)) * 2), compare_results.UNORDERED)
        self.assertEqual(pair(thirty, range(100, 130)), compare_results.ROW_LIMIT)
        # it returned fewer than the LIMIT asks for: that is all it has
        self.assertEqual(pair(thirty, list(range(9)) * 2 + list(range(100, 107))), compare_results.DIFFERENT)
        self.assertEqual(pair(thirty, range(25)), compare_results.ROW_LIMIT)
        # a LIMIT as high as the store's limit: nothing new
        twenty = "SELECT ?x WHERE { ?s ?p ?x } LIMIT 20"
        self.assertEqual(pair(twenty, range(100, 120)), compare_results.UNORDERED)
        self.assertEqual(pair(twenty, range(17)), compare_results.DIFFERENT)
        self.assertEqual(pair(twenty, range(100, 120), max_rows_limit=20), compare_results.UNORDERED)
        # with ORDER BY the query cuts nothing at will
        ordered = "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x LIMIT 30"
        self.assertEqual(pair(ordered, list(range(100, 115)) * 2), compare_results.DIFFERENT)
        self.assertEqual(pair(ordered, range(100, 130)), compare_results.ROW_LIMIT)
        # a cut inside a subquery, or an OFFSET: the number of rows says nothing
        inner = "SELECT ?x WHERE { { SELECT ?x WHERE { ?s ?p ?x } LIMIT 30 } }"
        self.assertEqual(pair(inner, range(100, 117)), compare_results.UNORDERED)
        self.assertEqual(pair(inner + " LIMIT 30", range(100, 117)), compare_results.UNORDERED)
        self.assertEqual(pair("SELECT ?x WHERE { ?s ?p ?x } OFFSET 5", range(100, 117)), compare_results.UNORDERED)
        self.assertEqual(pair("SELECT ?x WHERE { ?s ?p ?x } LIMIT 30 OFFSET 5", range(100, 117)),
                         compare_results.UNORDERED)

    def test_both_at_the_same_row_limit_and_the_query_orders_its_rows(self):
        verdict = compare_results.verdict

        def pair(text, other, limit=20, **base):
            """The verdict on two answers of 20 rows that are both at their store's limit, both ways."""
            one = self.record(range(20), sparql=text, **(base or {"max_rows": 20}))
            two = self.record(other, sparql=text, max_rows=limit)
            self.assertEqual(verdict(two, one), verdict(one, two))
            return verdict(one, two)
        ordered = "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x"
        # the cut comes after the ordering: both hold the first 20 rows, so other rows are a difference
        self.assertEqual(pair(ordered, range(1, 21)), compare_results.DIFFERENT)
        self.assertEqual(pair(ordered, range(100, 120)), compare_results.DIFFERENT)
        self.assertEqual(pair(ordered, range(20)), compare_results.IDENTICAL)
        self.assertEqual(pair(ordered, range(1, 21), max_rows_limit=20), compare_results.DIFFERENT)
        self.assertEqual(pair(ordered + " LIMIT 30", range(1, 21)), compare_results.DIFFERENT)
        self.assertEqual(pair("SELECT ?x WHERE { ?s ?p ?x } ORDER BY DESC(?x) OFFSET 5", range(1, 21)),
                         compare_results.DIFFERENT)
        # without an ORDER BY of the query itself, or at another limit, the stores kept what they chose
        self.assertEqual(pair("SELECT ?x WHERE { ?s ?p ?x }", range(1, 21)), compare_results.ROW_LIMIT)
        self.assertEqual(pair("SELECT ?x WHERE { { SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x } }", range(1, 21)),
                         compare_results.ROW_LIMIT)
        self.assertEqual(pair(ordered, range(1, 16), limit=15), compare_results.ROW_LIMIT)
        # ordered, with an unordered cut inside: the rows that were ordered are up to the store
        inner = "SELECT ?x WHERE { { SELECT ?x WHERE { ?s ?p ?x } LIMIT 40 } } ORDER BY ?x"
        self.assertEqual(pair(inner, range(1, 21)), compare_results.UNORDERED)

    def test_a_limit_of_the_query_that_is_no_higher_leaves_the_usual_verdicts(self):
        verdict = compare_results.verdict
        ordered = "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x LIMIT 20"
        page = self.record(list(range(10)) * 2, sparql=ordered, max_rows=20)  # 20 rows, the header, nothing cut
        other = self.record(range(100, 120), sparql=ordered)
        self.assertEqual(verdict(page, other), compare_results.DIFFERENT)  # more distinct rows prove nothing here
        self.assertEqual(verdict(other, page), compare_results.DIFFERENT)
        self.assertEqual(verdict(page, self.record(range(100, 120), sparql=ordered, max_rows=20)),
                         compare_results.DIFFERENT)
        self.assertEqual(verdict(page, self.record(range(10), sparql=ordered)), compare_results.DUPLICATES)

    def test_the_hint_for_other_values_does_not_depend_on_the_row_limit(self):
        self.assertTrue(compare_results.same_counts(self.record(range(20), max_rows=20), self.record(range(30, 50))))
        self.assertFalse(compare_results.same_counts(self.record(range(20)), self.record(range(21))))
        self.assertFalse(compare_results.same_counts(self.record(range(20)), self.record(list(range(10)) * 2)))
        self.assertFalse(compare_results.same_counts({"answer": "boolean", "boolean": True},
                                                     {"answer": "boolean", "boolean": False}))
        first, second = (os.path.join(self.folder.name, "hint.%d.jsonl" % number) for number in (1, 2))
        for path, record in ((first, self.record(range(20), max_rows=20)), (second, self.record(range(30, 50)))):
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(json.dumps(record) + "\n")
        report = self.compare(first, second)
        self.assertIn("baseline : 20 rows (20 distinct), at the store's row limit of 20\n", report)
        self.assertIn("candidate: 20 rows (20 distinct)  (same count, other values)", report)

    def test_the_comparison_counts_the_answers_at_a_row_limit(self):
        baseline = self.replay(self.TEXTS, name="baseline")[4]
        # the other store has no row limit: more rows where the first was cut
        longer = [text.replace("maxrows20", "x").replace("stream20", "y").replace("maxrows15", "z")
                  .replace("rows20", "rows50").replace("rows15", "rows10") for text in self.TEXTS]
        candidate = os.path.join(self.folder.name, "%s.candidate.jsonl" % self.id())
        other = self.replay(longer, name="other")[4]
        with open(other, encoding="utf-8") as handle, open(candidate, "w", encoding="utf-8") as out:
            for number, line in enumerate(handle):
                item = json.loads(line)
                if number:
                    item["sparql"] = self.TEXTS[number - 1]  # the same list, as two stores would get it
                out.write(json.dumps(item) + "\n")
        details = os.path.join(self.folder.name, "%s.json" % self.id())
        report = self.compare(baseline, candidate, "--json", details)
        for name, count in ((compare_results.ROW_LIMIT, 2),    # r1 and r3
                            (compare_results.DIFFERENT, 1)):   # r7: 15 rows cut, 10 on the other
            self.assertIn("  %-40s %8d  " % (name, count), report)  # the columns line up
            self.assertLessEqual(len(name), 40)
        self.assertIn("Row limit: 3 answers of the baseline have as many rows as the row limit the store named, and "
                      "may be cut short (1 at a limit of 15 rows, 2 at a limit of 20 rows).", report)
        self.assertNotIn("of the candidate", report)
        self.assertIn("baseline : 20 rows (20 distinct), at the store's row limit of 20", report)
        self.assertIn("candidate: 50 rows (50 distinct)\n", report)
        with open(details, encoding="utf-8") as handle:
            written = json.load(handle)
        self.assertEqual(written["baseline_row_limits"], {"15": 1, "20": 2})
        self.assertEqual(written["candidate_row_limits"], {})
        one = self.compare(candidate, self.replay(self.TEXTS[:1], name="one")[4])
        self.assertIn("Row limit: 1 answer of the candidate has as many rows as the row limit the store named, and "
                      "may be cut short (1 at a limit of 20 rows).", one)


if __name__ == "__main__":
    unittest.main()
