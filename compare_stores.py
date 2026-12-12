#!/usr/bin/env python3
"""Do two stores hold the same data? Counts the triples per named graph on
both stores and lists the graphs where the counts differ.

usage: compare_stores.py A_URL B_URL [--label-a NAME] [--label-b NAME]
                         [--graph IRI ...] [--all-graphs] [--explain N]
                         [--redact] [--list N] [--page N] [--timeout SECONDS]

Use it before a comparison of two stores on captured traffic (nearline.py),
to see that both start from the same data, and afterwards, to see in which
graphs they have grown apart. Against the live store it shows whether a
replica that was fed from the capture still follows it.

The stores are only read. One query counts every graph, so on a large store
it is a heavy one: Oxigraph 0.5.13 needs 8 s for it on 10 million triples.
The graphs are asked for in pages. A store that changes between two pages can
shift a graph from one page to the other, so compare stores that are at rest,
or read a difference on a store in use as a hint.

The same count does not prove the same triples; another count does prove a
difference. A count can differ without a lost update: a store that reads
"100"^^xsd:decimal and 100 as one value keeps one triple where another store
keeps two.

Exit status: 0 the same count in every graph, 1 a difference, 2 the check
could not be done.
"""

import argparse
import hashlib
import json
import re
import sys
import urllib.error
import urllib.parse
import urllib.request

COUNTS = "SELECT ?g (COUNT(*) AS ?n) WHERE {{ GRAPH ?g {{ ?s ?p ?o }} }} GROUP BY ?g ORDER BY ?g LIMIT {limit} OFFSET {offset}"
ONE_GRAPH = "SELECT (COUNT(*) AS ?n) WHERE {{ GRAPH <{graph}> {{ ?s ?p ?o }} }}"
PREDICATES = "SELECT ?p (COUNT(*) AS ?n) WHERE {{ GRAPH <{graph}> {{ ?s ?p ?o }} }} GROUP BY ?p ORDER BY ?p LIMIT {limit} OFFSET {offset}"
# Graphs that Virtuoso fills itself. One of these that only one store has is
# not a difference between the data of the two.
OWN_GRAPHS = re.compile(r"http://www\.openlinksw\.com/schemas/virtrdf#|http://www\.w3\.org/2002/07/owl#"
                        r"|http://www\.w3\.org/ns/ldp#|urn:activitystreams-owl:map|urn:core:services:sparql"
                        r"|https?://[^/]+/DAV/")
NOT_IN_AN_IRI = re.compile(r'[\x00-\x20<>"{}|^`\\]')


class CheckFailed(Exception):
    """The check could not be done."""


def ask(url, query, timeout):
    """The rows of a SELECT as dicts of plain values, and the row limit the store named."""
    request = urllib.request.Request(
        url, data=urllib.parse.urlencode({"query": query}).encode(), method="POST",
        headers={"Content-Type": "application/x-www-form-urlencoded", "Accept": "application/sparql-results+json"})
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            limit = response.headers.get("X-SPARQL-MaxRows") or ""
            bindings = json.loads(response.read().decode("utf-8"))["results"]["bindings"]
    except urllib.error.HTTPError as exc:
        raise CheckFailed(f"{url} answered HTTP {exc.code}") from None
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise CheckFailed(f"{url}: {type(exc).__name__}: {exc}") from None
    rows = [{name: term.get("value") for name, term in row.items()} for row in bindings]
    return rows, int(limit) if limit.isascii() and limit.isdigit() else None


def paged(url, template, key, page, timeout, **names):
    """All rows of a counting query as {value of ``key``: count}, page by page.

    A store with a row limit of its own below the page cuts the answer there
    and names the limit; the next pages then have that size."""
    counts, offset = {}, 0
    while True:
        rows, limit = ask(url, template.format(limit=page, offset=offset, **names), timeout)
        for row in rows:
            try:
                name, count = row[key], int(row["n"])
            except (KeyError, TypeError, ValueError):
                raise CheckFailed(f"{url}: a row without ?{key} or without a count") from None
            if name in counts:
                raise CheckFailed(f"{url} returned {name!r} on two pages: it changed while it was read")
            counts[name] = count
        if len(rows) < page and not (rows and limit == len(rows)):
            return counts
        page = len(rows)
        offset += page


def graph_counts(url, page=10000, timeout=600, graphs=None):
    """{graph: number of triples}; with ``graphs`` for those graphs only."""
    if graphs is None:
        return paged(url, COUNTS, "g", page, timeout)
    counts = {}
    for graph in graphs:
        rows, _ = ask(url, ONE_GRAPH.format(graph=graph), timeout)
        try:
            count = int(rows[0]["n"])
        except (IndexError, KeyError, TypeError, ValueError):
            raise CheckFailed(f"{url}: no count for a graph") from None
        if count:
            counts[graph] = count
    return counts


def compare(first, second, all_graphs=False):
    """What differs between two {graph: count}. Graphs a store keeps for itself and
    only one store has are set apart, unless ``all_graphs``."""
    own = sorted(graph for graph in set(first) ^ set(second) if not all_graphs and OWN_GRAPHS.fullmatch(graph))
    left = {graph: count for graph, count in first.items() if graph not in own}
    right = {graph: count for graph, count in second.items() if graph not in own}
    return {
        "graphs": [len(left), len(right)],
        "triples": [sum(left.values()), sum(right.values())],
        "only_a": sorted(set(left) - set(right)),
        "only_b": sorted(set(right) - set(left)),
        "different": sorted(graph for graph in set(left) & set(right) if left[graph] != right[graph]),
        "own_graphs_left_out": own,
        "counts": (left, right),
    }


def same(result):
    return not (result["only_a"] or result["only_b"] or result["different"])


def hashed(name):
    return "sha256:" + hashlib.sha256(name.encode("utf-8", "backslashreplace")).hexdigest()[:16]


def brief(result, examples=20):
    """The outcome in numbers, with the graphs that differ by hash only."""
    differing = result["only_a"] + result["only_b"] + result["different"]
    return {"graphs": result["graphs"], "triples": result["triples"], "only_a": len(result["only_a"]),
            "only_b": len(result["only_b"]), "different": len(result["different"]),
            "own_graphs_left_out": len(result["own_graphs_left_out"]),
            "graphs_that_differ": [hashed(graph) for graph in differing[:examples]]}


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("a_url", metavar="A_URL", help="SPARQL endpoint of the first store")
    parser.add_argument("b_url", metavar="B_URL", help="SPARQL endpoint of the second store")
    parser.add_argument("--label-a", default="A", metavar="NAME", help="name of the first store in the report")
    parser.add_argument("--label-b", default="B", metavar="NAME", help="name of the second store in the report")
    parser.add_argument("--graph", action="append", default=[], metavar="IRI",
                        help="compare this graph only; repeat for more (one small query per graph)")
    parser.add_argument("--all-graphs", action="store_true",
                        help="also count as a difference a graph that Virtuoso fills itself and only one store has")
    parser.add_argument("--explain", type=int, default=0, metavar="N",
                        help="for the first N graphs with another count, count per predicate on both stores")
    parser.add_argument("--redact", action="store_true",
                        help="print a hash instead of the name of a graph or predicate")
    parser.add_argument("--list", type=int, default=20, metavar="N", dest="listed",
                        help="graphs to list per kind of difference (default: 20)")
    parser.add_argument("--page", type=int, default=10000, metavar="N",
                        help="graphs to ask for per query (default: 10000)")
    parser.add_argument("--timeout", type=float, default=600, metavar="SECONDS",
                        help="how long a store gets for one query (default: 600)")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    if args.page < 1:
        sys.exit("--page: give 1 or more")
    for graph in args.graph:
        if NOT_IN_AN_IRI.search(graph):
            sys.exit(f"--graph: {graph!r} is not an IRI")
    shown = hashed if args.redact else str
    labels = (args.label_a, args.label_b)
    try:
        first, second = (graph_counts(url, args.page, args.timeout, args.graph or None)
                         for url in (args.a_url, args.b_url))
        result = compare(first, second, args.all_graphs)
        left, right = result["counts"]
        width = max(len(label) for label in labels)
        for label, graphs, triples in zip(labels, result["graphs"], result["triples"]):
            print(f"{label:<{width}} : {triples} triples in {graphs} graphs")
        if result["own_graphs_left_out"]:
            print(f"Left out: {len(result['own_graphs_left_out'])} graphs that Virtuoso fills itself and only one "
                  f"store has (--all-graphs counts them)")
        for title, graphs in ((f"Only on {labels[0]}", result["only_a"]), (f"Only on {labels[1]}", result["only_b"]),
                              ("Another count", result["different"])):
            if not graphs:
                continue
            print(f"\n{title}: {len(graphs)} graph{'' if len(graphs) == 1 else 's'}")
            for graph in graphs[:args.listed]:
                print(f"  {shown(graph)}  {left.get(graph, '-')} / {right.get(graph, '-')}")
            if len(graphs) > args.listed:
                print(f"  ... and {len(graphs) - args.listed} more")
        for graph in result["different"][:max(0, args.explain)]:
            per_store = [paged(url, PREDICATES, "p", args.page, args.timeout, graph=graph)
                         for url in (args.a_url, args.b_url)]
            print(f"\nPer predicate in {shown(graph)} ({labels[0]} / {labels[1]}):")
            for predicate in sorted(set(per_store[0]) | set(per_store[1])):
                counts = [store.get(predicate, 0) for store in per_store]
                if counts[0] != counts[1]:
                    print(f"  {shown(predicate)}  {counts[0]} / {counts[1]}")
    except CheckFailed as exc:
        print(f"The check could not be done: {exc}", file=sys.stderr)
        sys.exit(2)
    if same(result):
        print("\nThe same count in every graph.")
        return
    differing = len(result["only_a"]) + len(result["only_b"]) + len(result["different"])
    print(f"\nDifferent: {differing} graph{'' if differing == 1 else 's'}.")
    sys.exit(1)


if __name__ == "__main__":
    main()
