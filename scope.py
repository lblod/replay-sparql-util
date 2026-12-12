#!/usr/bin/env python3
"""Rewrite how the graph scope of a query is written.

sparql-parser (mu-authorization) scopes a read by adding one ``FROM <graph>``
per graph the caller may read. Triplestores differ a lot in how well they
handle that form. This module rewrites such a query into an equivalent one
without FROM, so that a replay can measure the alternatives on captured traffic:

  filter  every triple pattern in its own ``GRAPH ?g { ... }`` block. The first
          pattern of a part that a store evaluates on its own takes its graph
          from VALUES (one lookup per allowed graph): the first pattern of the
          query, of a subquery, of a MINUS group and of a group that stands
          first in its group. Every other pattern joins rows that are there
          already; it is matched in any graph and then filtered on the allowed
          graphs.
  union   every triple pattern as a UNION of ``GRAPH <g> { ... }`` blocks, one
          per allowed graph.

Both say the same as the FROM list: each triple pattern may match in any of
the allowed graphs. A triple that sits in several allowed graphs matches once
per graph, which is also what Virtuoso and Oxigraph 0.5 return for a FROM list;
a store that returns it once under FROM will show extra duplicates. A graph
that the FROM list names twice counts once, as on Virtuoso and QLever;
Oxigraph 0.5 counts it twice under FROM.

The rewriter is conservative. It understands basic triple patterns (with ``;``
and ``,``), sequence and inverse paths, OPTIONAL, MINUS, UNION, nested groups,
subqueries, FILTER, BIND, VALUES, and [NOT] EXISTS in a FILTER or BIND.
Everything else is refused with a reason and the query is to be sent as it is:
SELECT *, GRAPH, SERVICE, FROM NAMED, blank nodes, collections, the path
operators ``|``, ``*``, ``+``, ``?`` and ``!``, EXISTS outside the WHERE group
(in a SELECT expression, HAVING or ORDER BY), and COUNT(DISTINCT *) where the
rewrite adds variables (always in the filter encoding, for a sequence path in
the union encoding).

With more than one graph in the FROM list the union encoding also refuses
OPTIONAL, MINUS and [NOT] EXISTS. Virtuoso 1.3.1 can answer those wrongly once
their group holds UNIONs: a MINUS or an EXISTS has no effect, and the values
of an OPTIONAL are joined to the wrong rows. Oxigraph and QLever answer the
same texts correctly. With one graph no UNION is written, and Virtuoso answers
them correctly. Always compare the answers of a rewritten replay with those of
the unchanged one (compare_results.py): that is how these problems were found.

Command line, to see what a query becomes:  scope.py filter|union < query.rq

Apart from the rewriting, union_parameter() tells which requests name no graphs
to read, and so need a request parameter on Oxigraph to read what they read on
Virtuoso and QLever.
"""

import collections
import re
import sys

ENCODINGS = ("filter", "union")

Token = collections.namedtuple("Token", "kind text start end")

_TOKEN_RE = re.compile(r"""
    (?P<ws>\s+)
  | (?P<comment>\#[^\n]*)
  | (?P<iri><[^<>"{}|^`\\\s]*>)
  | (?P<string>\"\"\"(?:[^"\\]|\\.|"(?!""))*\"\"\"|'''(?:[^'\\]|\\.|'(?!''))*'''
               |"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*')
  | (?P<var>[?$]\w+)
  | (?P<bnode>_:[\w-]+(?:\.[\w-]+)*)
  | (?P<pname>(?:[^\W\d_][\w\u00B7\u0300-\u036F\u203F\u2040-]*(?:\.[\w\u00B7\u0300-\u036F\u203F\u2040-]+)*)?
              :(?:(?:[\w:%-]|\\.)
                  (?:[\w:%\u00B7\u0300-\u036F\u203F\u2040-]|\\.|\.(?=[\w:%\\\u00B7\u0300-\u036F\u203F\u2040-]))*)?)
  | (?P<number>[+-]?(?:\d+\.\d+|\.\d+|\d+)(?:[eE][+-]?\d+)?)
  | (?P<word>[^\W\d]\w*)
  | (?P<lang>@[A-Za-z]+(?:-[A-Za-z0-9]+)*)
  | (?P<dtype>\^\^)
  | (?P<punct>[{}()\[\].;,*/|^+?!=<>&-])
""", re.X | re.S)

_BLOCK_KEYWORDS = frozenset(("optional", "minus", "graph", "service", "filter", "bind", "values", "union"))


class Unsupported(Exception):
    """The query has a shape the rewriter does not handle; it must be sent unchanged."""


def tokenize(text):
    tokens, position = [], 0
    while position < len(text):
        match = _TOKEN_RE.match(text, position)
        if not match:
            raise Unsupported("text the tokenizer does not recognise")
        if match.lastgroup not in ("ws", "comment"):
            tokens.append(Token(match.lastgroup, match.group(), match.start(), match.end()))
        position = match.end()
    return tokens


class _Rewriter:
    def __init__(self, text, encoding):
        if encoding not in ENCODINGS:
            raise ValueError("unknown scope encoding %r" % (encoding,))
        self.text, self.encoding = text, encoding
        self.tokens = tokenize(text)
        self.names = {token.text[1:] for token in self.tokens if token.kind == "var"}
        self.counter = 0
        self.graphs = []

    # -- helpers

    def tok(self, index):
        if index >= len(self.tokens):
            raise Unsupported("unexpected end of the query")
        return self.tokens[index]

    def word(self, index):
        token = self.tok(index)
        return token.text.lower() if token.kind == "word" else None

    def fresh(self, stem):
        while True:
            self.counter += 1
            name = "__%s%d" % (stem, self.counter)
            if name not in self.names:
                return "?" + name

    # -- the query

    def rewrite(self):
        """The rewritten query, or None when the query has no FROM list."""
        index = 0
        while self.word(index) in ("base", "prefix"):
            index += 2 if self.word(index) == "base" else 3
        form = self.word(index)
        if form not in ("select", "ask", "construct"):
            raise Unsupported("not a SELECT, ASK or CONSTRUCT query")
        index += 1
        refusal = None
        if form == "select":
            index, refusal = self.projection(index, "SELECT *")
        elif form == "construct":
            if self.tok(index).text != "{":
                raise Unsupported("CONSTRUCT WHERE short form")
            index = self.skip_braces(index)
        first_from = index
        while self.word(index) == "from":
            if self.word(index + 1) == "named":
                raise Unsupported("FROM NAMED")
            if self.tok(index + 1).kind != "iri":
                raise Unsupported("FROM without an IRI")
            self.graphs.append(self.tok(index + 1).text)
            index += 2
        if not self.graphs:
            return None
        if refusal:
            raise Unsupported(refusal)
        self.graphs = list(dict.fromkeys(self.graphs))  # a graph named twice counts once
        after_from = index
        if self.word(index) == "where":
            index += 1
        if self.tok(index).text != "{":
            raise Unsupported("no WHERE group")
        body, end = self.group(index)
        if self.counter:
            self.refuse_distinct_star()  # the rewrite has added variables
        for token in self.tokens[end:]:
            if token.kind == "word" and token.text.lower() == "exists":
                # in HAVING or ORDER BY, where its group would be left without a scope
                raise Unsupported("EXISTS after the WHERE group")
        head = self.text[:self.tokens[first_from].start] + self.text[self.tokens[after_from].start:self.tokens[index].start]
        return head + body + self.text[self.tokens[end - 1].end:]

    def projection(self, index, star_reason):
        """Skip a SELECT clause up to FROM, WHERE or the group. Returns (index, reason);
        the reason says why the query cannot be rewritten: SELECT *, or an EXISTS."""
        depth, reason = 0, None
        while True:
            token = self.tok(index)
            if token.text == "(":
                depth += 1
            elif token.text == ")":
                depth -= 1
            elif depth == 0 and token.text == "*":
                reason = reason or star_reason  # the helper variables would show up in the answer
            elif depth == 0 and (token.text == "{" or self.word(index) in ("from", "where")):
                return index, reason
            elif token.text == "{" or self.word(index) == "exists":
                # the group of an EXISTS in a SELECT expression would be left without a scope
                reason = reason or "EXISTS in a SELECT clause"
            index += 1

    def refuse_distinct_star(self):
        """COUNT(DISTINCT *) counts over every variable in scope, the helper variables included."""
        for index in range(2, len(self.tokens)):
            before, distinct, star = self.tokens[index - 2:index + 1]
            if star.text == "*" and before.text == "(" and distinct.kind == "word" and distinct.text.lower() == "distinct":
                raise Unsupported("COUNT(DISTINCT *)")

    def not_in_union(self, construct):
        """Virtuoso 1.3.1 can answer these wrongly once their group holds UNIONs (measured).
        With one graph the union encoding writes no UNION, and the answers were right."""
        if self.encoding == "union" and len(self.graphs) > 1:
            raise Unsupported("%s in the union encoding" % construct)

    def skip_braces(self, index):
        depth = 0
        while True:
            text = self.tok(index).text
            if text == "{":
                depth += 1
            elif text == "}":
                depth -= 1
                if depth == 0:
                    return index + 1
            index += 1

    # -- group graph patterns

    def group(self, index, joined=False):
        """Rewrite the group that starts at the brace ``index``; returns (text, index after it).

        ``joined`` says that the group joins rows that patterns before it have
        produced. Its patterns are then looked up with a term they share with those
        rows, and filtering on the graph afterwards is cheap. A group that starts
        from nothing would be matched over the whole store first, so its first
        pattern takes its graph from VALUES (filter encoding)."""
        if self.word(index + 1) == "select":
            return self.subquery(index)  # the group is a subquery, evaluated on its own
        out = ["{"]
        index += 1
        while True:
            token = self.tok(index)
            word = self.word(index)
            if token.text == "}":
                out.append("}")
                return " ".join(out), index + 1
            if token.text == ".":
                index += 1
            elif token.text == "{":
                text, index = self.group(index, joined)
                out.append(text)
                if self.word(index) != "union":  # the operands of a UNION all start the same way
                    joined = True
            elif word in ("optional", "minus"):
                self.not_in_union(word.upper())
                if self.tok(index + 1).text != "{":
                    raise Unsupported("%s without a group" % word.upper())
                # a MINUS group is evaluated on its own, whatever stands before it
                text, index = self.group(index + 1, joined and word == "optional")
                out.append("%s %s" % (word.upper(), text))
            elif word == "union":
                out.append("UNION")
                index += 1
            elif word in ("graph", "service"):
                raise Unsupported("%s pattern" % word.upper())
            elif word == "filter":
                text, index = self.constraint(index + 1)
                out.append("FILTER " + text)
            elif word == "bind":
                text, index = self.expression(index + 1)
                out.append("BIND" + text)
            elif word == "values":
                text, index = self.values(index)
                out.append(text)
            else:
                triples, index = self.triples(index)
                for triple in triples:
                    out.append(self.scoped(triple, anchor=not joined))
                    joined = True

    def subquery(self, index):
        start = index
        index, refusal = self.projection(index + 2, "SELECT * in a subquery")
        if refusal:
            raise Unsupported(refusal)
        if self.word(index) == "from":
            raise Unsupported("FROM in a subquery")
        if self.word(index) == "where":
            index += 1
        if self.tok(index).text != "{":
            raise Unsupported("subquery without a group")
        header = self.text[self.tokens[start].start:self.tokens[index].start]
        body, end = self.group(index)
        close = end
        while self.tok(close).text != "}":
            if self.word(close) == "values":
                close = self.values(close)[1]  # a VALUES block after the solution modifiers
                continue
            if self.tok(close).text == "{":
                raise Unsupported("braces in the solution modifiers of a subquery")
            close += 1
        return header + body + self.text[self.tokens[end - 1].end:self.tokens[close].end], close + 1

    def constraint(self, index):
        token = self.tok(index)
        if token.text == "(":
            return self.expression(index)
        negated = self.word(index) == "not"
        if negated:
            index += 1
        if self.word(index) == "exists":
            self.not_in_union("EXISTS")
            if self.tok(index + 1).text != "{":
                raise Unsupported("EXISTS without a group")
            text, index = self.group(index + 1, joined=True)  # tested per row of its group
            return ("NOT EXISTS " if negated else "EXISTS ") + text, index
        token = self.tok(index)
        if not negated and token.kind in ("word", "iri", "pname") and self.tok(index + 1).text == "(":
            text, end = self.expression(index + 1)
            return token.text + text, end
        raise Unsupported("a FILTER form the rewriter does not know")

    def expression(self, index):
        """Copy the parenthesised expression at ``index``, rewriting the groups of EXISTS inside it."""
        if self.tok(index).text != "(":
            raise Unsupported("expression without parentheses")
        out, depth, cursor = [], 0, self.tokens[index].start
        while True:
            token = self.tok(index)
            if token.text == "(":
                depth += 1
            elif token.text == ")":
                depth -= 1
                if depth == 0:
                    out.append(self.text[cursor:token.end])
                    return "".join(out), index + 1
            elif self.word(index) == "exists":
                self.not_in_union("EXISTS")
                if self.tok(index + 1).text != "{":
                    raise Unsupported("EXISTS without a group")
                out.append(self.text[cursor:token.end] + " ")
                text, index = self.group(index + 1, joined=True)
                out.append(text)
                cursor = self.tokens[index - 1].end
                continue
            elif token.text in "{}":
                raise Unsupported("braces in an expression")
            index += 1

    def values(self, index):
        start = index
        while self.tok(index).text != "{":
            index += 1
        end = self.skip_braces(index)
        return self.text[self.tokens[start].start:self.tokens[end - 1].end], end

    # -- triples

    def triples(self, index):
        """Parse one subject with its predicates and objects; returns (simple triples, index after it)."""
        result = []
        subject, index = self.term(index, "subject")
        while True:
            steps, index = self.verb(index)
            while True:
                obj, index = self.term(index, "object")
                result.extend(self.expand(subject, steps, obj))
                if self.tok(index).text != ",":
                    break
                index += 1
            if self.tok(index).text != ";":
                break
            while self.tok(index).text == ";":
                index += 1
            if self.tok(index).text in (".", "}", "{") or self.word(index) in _BLOCK_KEYWORDS:
                break  # a trailing semicolon
        if self.tok(index).text == ".":
            index += 1
        return result, index

    def term(self, index, role):
        token = self.tok(index)
        if token.kind in ("var", "iri", "pname"):
            return token.text, index + 1
        if role == "object":
            if token.kind == "string":
                following = self.tok(index + 1)
                if following.kind == "lang":
                    return token.text + following.text, index + 2
                if following.kind == "dtype":
                    datatype = self.tok(index + 2)
                    if datatype.kind not in ("iri", "pname"):
                        raise Unsupported("a literal with an unexpected datatype")
                    return token.text + "^^" + datatype.text, index + 3
                return token.text, index + 1
            if token.kind == "number" or self.word(index) in ("true", "false"):
                return token.text, index + 1
        if token.kind == "bnode" or token.text in ("[", "("):
            raise Unsupported("a blank node or collection in a triple pattern")
        raise Unsupported("an unexpected %s in a triple pattern" % role)

    def verb(self, index):
        """A variable, or a path of IRIs joined by '/', each optionally inverted with '^'."""
        if self.tok(index).kind == "var":
            return [(False, self.tok(index).text)], index + 1
        steps = []
        while True:
            inverse = self.tok(index).text == "^"
            if inverse:
                index += 1
            token = self.tok(index)
            if token.kind not in ("iri", "pname") and token.text != "a":
                raise Unsupported("a property path the rewriter does not handle")
            steps.append((inverse, token.text))
            index += 1
            following = self.tok(index).text
            if following == "/":
                index += 1
            elif following in ("|", "*", "+", "?", "!", "(") or (following == "^" and self.tok(index).kind == "punct"):
                raise Unsupported("a property path the rewriter does not handle")
            else:
                return steps, index

    def expand(self, subject, steps, obj):
        triples, current = [], subject
        for number, (inverse, predicate) in enumerate(steps, 1):
            target = obj if number == len(steps) else self.fresh("p")
            triples.append((target, predicate, current) if inverse else (current, predicate, target))
            current = target
        return triples

    def scoped(self, triple, anchor):
        pattern = "%s %s %s ." % triple
        if self.encoding == "union":
            if len(self.graphs) == 1:
                return "GRAPH %s { %s }" % (self.graphs[0], pattern)
            return " UNION ".join("{ GRAPH %s { %s } }" % (graph, pattern) for graph in self.graphs)
        variable = self.fresh("g")
        if anchor:
            return "VALUES %s { %s } GRAPH %s { %s }" % (variable, " ".join(self.graphs), variable, pattern)
        return "GRAPH %s { %s } FILTER(%s IN (%s))" % (variable, pattern, variable, ", ".join(self.graphs))


def rewrite_scope(sparql, encoding):
    """Rewrite the FROM list of a query into ``encoding`` ("filter" or "union").

    Returns (query, note). The query is None when it is to be sent as it is; the
    note is then "no FROM list" or "unsupported: <reason>", and "rewritten" otherwise."""
    try:
        text = _Rewriter(sparql, encoding).rewrite()
    except Unsupported as reason:
        return None, "unsupported: %s" % reason
    if text is None:
        return None, "no FROM list"
    return text, "rewritten"


UNION_READ = "union-default-graph"
UNION_UPDATE = "using-union-graph"
MIXED = "one operation names its graphs with USING or WITH, another reads without"


def union_parameter(sparql, update=False):
    """The request parameter that makes Oxigraph read all graphs for a request
    that does not name the graphs it reads.

    Virtuoso and QLever evaluate such a request over all graphs. Oxigraph
    evaluates it over its default graph, which holds nothing in a store that
    keeps everything in named graphs, unless the request carries this
    parameter. With the parameter Oxigraph ignores the FROM list of a query
    without a word, and refuses an update that has a USING or WITH. So it must
    go with exactly the requests that name no graphs.

    Returns (parameter, note):
      a query without FROM or FROM NAMED       (UNION_READ, None)
      a query with one                         (None, None)
      an update with a WHERE and no USING or WITH anywhere
                                               (UNION_UPDATE, None)
      an update without a WHERE (INSERT DATA, CLEAR, ...), or one in which
      every operation with a WHERE has a USING or WITH
                                               (None, None)
      an update in which one operation has a USING or WITH and another reads
      without: no single request says both     (None, MIXED)
      a text the tokenizer does not recognise  (None, "unsupported: ...")

    A keyword counts where the grammar puts these clauses: outside every pair of
    braces. Strings, IRIs and comments are skipped."""
    try:
        tokens = tokenize(sparql)
    except Unsupported as reason:
        return None, "unsupported: %s" % reason
    depth, operations = 0, [set()]  # per operation of an update: its keywords outside braces
    for token in tokens:
        if token.kind == "punct" and token.text == "{":
            depth += 1
        elif token.kind == "punct" and token.text == "}":
            depth -= 1
        elif depth == 0 and update and token.kind == "punct" and token.text == ";":
            operations.append(set())
        elif depth == 0 and token.kind == "word":
            operations[-1].add(token.text.lower())
    if not update:
        return (None, None) if "from" in operations[0] else (UNION_READ, None)
    named = [bool(words & {"using", "with"}) for words in operations]
    if not any("where" in words and not names for words, names in zip(operations, named)):
        return None, None
    if any(named):
        return None, MIXED
    return UNION_UPDATE, None


PADDING_GRAPH = "<http://padding.invalid/graph/%d>"
TOO_FEW = "too few padding graphs left, the query names some already"

_IRI_RE = re.compile(r'<[A-Za-z][A-Za-z0-9+.-]*:[^<>"{}|^`\\\s]*>')  # absolute: a scheme and a colon


def read_padding_graphs(path):
    """The IRIs listed in a file, one per line with or without angle brackets, as
    ``<iri>`` terms without repeats. Empty lines and lines that start with # are skipped.
    A line that is no absolute IRI stops the run, such as the header line of a saved
    query result."""
    graphs = []
    with open(path, encoding="utf-8-sig") as handle:  # without a byte order mark
        for number, line in enumerate(handle, 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            graph = line if line.startswith("<") else "<%s>" % line
            if not _IRI_RE.fullmatch(graph):
                raise ValueError("%s: line %d is not an IRI: %s" % (path, number, line))
            graphs.append(graph)
    return list(dict.fromkeys(graphs))


def pad_scope(sparql, count, graphs=None):
    """Add ``count`` graphs that hold nothing to the FROM list of a query.

    The answer stays the same, since an empty graph adds nothing, while the scope
    gets longer: the difference in duration is what a longer FROM list costs by
    itself, apart from any extra data. The added graphs are names that do not
    exist (PADDING_GRAPH), or the first ``count`` of ``graphs`` (``<iri>`` terms)
    that the query does not name already; those must name no graph that holds
    data. Returns (query, note) like rewrite_scope. The query is None when it is
    to be sent as it is: with the note "no FROM list" when there is nothing to
    pad, and TOO_FEW when the query names some of ``graphs`` already and fewer
    than ``count`` are left."""
    try:
        tokens = tokenize(sparql)
    except Unsupported as reason:
        return None, "unsupported: %s" % reason
    depth, last, named = 0, None, set()
    for index, token in enumerate(tokens[:-1]):
        if token.text == "{":
            depth += 1
        elif token.text == "}":
            depth -= 1
        elif depth == 0 and token.kind == "word" and token.text.lower() == "from" and tokens[index + 1].kind == "iri":
            last = tokens[index + 1]
            named.add(last.text)
    if last is None:
        return None, "no FROM list"
    if graphs is None:
        graphs = [PADDING_GRAPH % number for number in range(1, count + 1)]
    extra = [graph for graph in graphs if graph not in named][:count]
    if len(extra) < count:
        return None, TOO_FEW  # a shorter list would not compare with the other padded reads
    return sparql[:last.end] + "".join(" FROM " + graph for graph in extra) + sparql[last.end:], "padded"


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in ENCODINGS:
        sys.exit("usage: scope.py %s < query.rq" % "|".join(ENCODINGS))
    rewritten, outcome = rewrite_scope(sys.stdin.read(), sys.argv[1])
    print(rewritten if rewritten is not None else "# %s" % outcome)
