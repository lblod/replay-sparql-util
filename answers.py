"""Answer signatures for replayed SPARQL requests.

A signature summarises what a store answered, so that two replays of the same
request list can be compared without keeping the responses:

  answer         "rows" (SELECT), "triples" (CONSTRUCT/DESCRIBE) or "boolean" (ASK)
  rows           number of solutions (or triples)
  distinct_rows  number of distinct solutions after value normalisation
  strict_hash    order-independent hash of the solutions as returned
  value_hash     the same after value-level normalisation of literals
  set_hash       hash of the distinct normalised solutions (ignores duplicates)
  boolean        the answer of an ASK
  body_error     set when the body of a 2xx response could not be read as an answer
  answer_skipped set when the body was larger than the configured limit

Why two levels. Stores rewrite literals when they store or return them, each in
its own way: xsd:int comes back as xsd:integer (Virtuoso, Oxigraph) or the other
way round (QLever), "+00:00" becomes "Z", "1"^^xsd:boolean becomes "true",
language tags are lower-cased, xsd:string is reported or left out, and Virtuoso
calls typed literals "typed-literal" in JSON. A byte-level comparison would flag
all of that. The strict level keeps terms as returned (apart from the JSON
dialect). The value level compares:

  * numbers by value, whatever their numeric datatype. Integers are exact.
    Numbers with a fractional part are compared to 10 significant digits,
    because stores print computed numbers (AVG, division) with different
    precision; decimals that differ only after the 10th digit count as equal.
    An xsd:float is first reduced to single precision (Virtuoso prints 0.7 as
    0.69999998807907104492);
  * booleans, and dateTimes with a time zone (as the same instant in UTC), by
    value; 24:00:00 is read as 00:00:00 of the next day;
  * language tags without regard to case, and xsd:string as a plain literal.

Years outside 1-9999 are not normalised and are compared as text.

Order is ignored on purpose: rows are compared as a multiset, and set_hash also
ignores duplicates, because stores differ in whether a triple that sits in
several graphs of the dataset is returned once or once per graph.

Blank node labels are store-specific. Within one answer they tell blank nodes
apart (two different blank nodes are two distinct rows); across answers only
their positions are compared.
"""

import hashlib
import io
import json
import math
import re
import struct
from datetime import datetime, timedelta
from decimal import MAX_PREC, Context, Decimal, InvalidOperation

XSD = "http://www.w3.org/2001/XMLSchema#"
STRING_TYPE = XSD + "string"
BOOLEAN_TYPE = XSD + "boolean"
DECIMAL_TYPE = XSD + "decimal"
DATE_TYPE = XSD + "date"
FLOAT_TYPE = XSD + "float"
DOUBLE_TYPE = XSD + "double"
DATETIME_TYPES = frozenset((XSD + "dateTime", XSD + "dateTimeStamp"))
INTEGER_TYPES = frozenset(XSD + name for name in (
    "integer", "int", "long", "short", "byte",
    "nonNegativeInteger", "positiveInteger", "nonPositiveInteger", "negativeInteger",
    "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte"))
NUMERIC_TYPES = INTEGER_TYPES | {DECIMAL_TYPE, FLOAT_TYPE, DOUBLE_TYPE}

GRAPH_MEDIA_TYPES = frozenset((
    "application/n-triples", "text/plain", "text/turtle", "application/x-turtle",
    "application/n-quads"))

DEFAULT_MAX_ANSWER_BYTES = 128 * 1024 * 1024
TIMEOUT_IN_BODY = "the store reported a timeout inside the response"

_EXACT = Context(prec=MAX_PREC)
_ROUNDED = Context(prec=10)
_MASK = (1 << 128) - 1

_DATETIME_RE = re.compile(
    r"^(-?\d{4,})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})(?:\.(\d+))?(Z|[+-]\d{2}:\d{2})?$")
_DATE_RE = re.compile(r"^(-?\d{4,}-\d{2}-\d{2})(Z|[+-]\d{2}:\d{2})?$")
_ESCAPE_RE = re.compile(r"\\(u[0-9A-Fa-f]{4}|U[0-9A-Fa-f]{8}|.)", re.S)
_SIMPLE_ESCAPES = {"t": "\t", "b": "\b", "n": "\n", "r": "\r", "f": "\f",
                   '"': '"', "'": "'", "\\": "\\"}
_NT_LINE_RE = re.compile(r"""^\s*
    (?:<(?P<s_iri>[^>]*)>|_:(?P<s_bnode>\S+))\s+
    <(?P<p>[^>]*)>\s+
    (?:<(?P<o_iri>[^>]*)>
      |_:(?P<o_bnode>\S+?)
      |"(?P<o_lit>(?:[^"\\]|\\.)*)"(?:@(?P<lang>[A-Za-z0-9-]+)|\^\^<(?P<dt>[^>]*)>)?)
    (?:\s+(?:<[^>]*>|_:\S+?))?      # graph of an N-Quads line, ignored
    \s*\.\s*$""", re.X | re.S)


# ---------------------------------------------------------------- terms

def strict_term(term):
    """A term of a SPARQL JSON result as a tuple, kept as returned.

    Only the JSON dialect is unified: Virtuoso's "typed-literal" and its "lang"
    key are read as "literal" and "xml:lang", and the blank nodes it writes as
    {"type": "uri", "value": "_:..."} in graph answers are read as blank nodes."""
    kind = term.get("type")
    value = str(term.get("value", ""))
    if kind == "uri":
        return ("bnode", value) if value.startswith("_:") else ("iri", value)
    if kind == "bnode":
        return ("bnode", value)
    if kind in ("literal", "typed-literal"):
        lang = term.get("xml:lang") or term.get("lang") or ""
        return ("literal", value, term.get("datatype") or "", lang)
    return ("other", json.dumps(term, sort_keys=True))


def _float32(number):
    return struct.unpack("<f", struct.pack("<f", number))[0]


def _number(value, datatype):
    text = value.strip()
    try:
        if datatype in (FLOAT_TYPE, DOUBLE_TYPE):
            low = text.lower()
            if low == "nan":
                return "NaN"
            if low in ("inf", "+inf"):
                return "INF"
            if low == "-inf":
                return "-INF"
            number = float(text)
            if datatype == FLOAT_TYPE:
                # the shortest text that still denotes the same single-precision value
                single = _float32(number)
                text = next(candidate for candidate in ("%.*g" % (digits, single) for digits in range(1, 10))
                            if _float32(float(candidate)) == single)
                number = Decimal(text)
            else:
                number = Decimal(repr(number))
        else:
            number = Decimal(text)
    except (InvalidOperation, ValueError, OverflowError, StopIteration, struct.error):
        return None
    if not number.is_finite():
        return None
    if datatype not in INTEGER_TYPES and number != number.to_integral_value():
        number = number.normalize(_ROUNDED)
    if number == 0:
        return "0"
    return format(number.normalize(_EXACT), "f")


def _datetime(value):
    match = _DATETIME_RE.match(value.strip())
    if not match:
        return None
    year, month, day, hour, minute, second, fraction, zone = match.groups()
    fraction = (fraction or "").rstrip("0")
    numbers = [int(part) for part in (year, month, day, hour, minute, second)]
    end_of_day = numbers[3] == 24 and numbers[4] == 0 and numbers[5] == 0 and not fraction
    suffix = ""
    if zone is not None or end_of_day:
        try:
            if end_of_day:
                moment = datetime(numbers[0], numbers[1], numbers[2]) + timedelta(days=1)
            else:
                moment = datetime(*numbers)
            if zone not in (None, "Z"):
                offset = timedelta(hours=int(zone[1:3]), minutes=int(zone[4:6]))
                moment = moment - offset if zone[0] == "+" else moment + offset
        except (ValueError, OverflowError):
            return None  # year outside 1-9999, hour 25, ...: leave the literal as it is
        numbers = [moment.year, moment.month, moment.day, moment.hour, moment.minute, moment.second]
        suffix = "" if zone is None else "Z"
    text = "%04d-%02d-%02dT%02d:%02d:%02d" % tuple(numbers)
    return text + ("." + fraction if fraction else "") + suffix


def _date(value):
    match = _DATE_RE.match(value.strip())
    if not match:
        return None
    day, zone = match.groups()
    if zone in ("Z", "+00:00", "-00:00"):
        return day + "Z"
    return day + (zone or "")


def value_term(term):
    """The value-level form of a strict term (see the module docstring)."""
    if term[0] != "literal":
        return term
    _, value, datatype, lang = term
    if lang:
        return ("literal", value, "", lang.lower())
    if not datatype or datatype == STRING_TYPE:
        return ("literal", value, "", "")
    if datatype in NUMERIC_TYPES:
        number = _number(value, datatype)
        if number is not None:
            return ("number", number)
    elif datatype == BOOLEAN_TYPE:
        text = value.strip().lower()
        if text in ("true", "1"):
            return ("boolean", "true")
        if text in ("false", "0"):
            return ("boolean", "false")
    elif datatype in DATETIME_TYPES:
        moment = _datetime(value)
        if moment is not None:
            return ("dateTime", moment)
    elif datatype == DATE_TYPE:
        day = _date(value)
        if day is not None:
            return ("date", day)
    return ("literal", value, datatype, "")


# ---------------------------------------------------------------- rows

def solution_rows(data):
    """Rows of a SPARQL JSON result: tuples of (variable, strict term), sorted by variable."""
    for binding in data["results"]["bindings"]:
        yield tuple(sorted((var, strict_term(term)) for var, term in binding.items()))


def _unescape(text):
    if "\\" not in text:
        return text

    def replace(match):
        code = match.group(1)
        if len(code) > 1:
            return chr(int(code[1:], 16))
        return _SIMPLE_ESCAPES.get(code, "\\" + code)
    return _ESCAPE_RE.sub(replace, text)


def triple_rows(body):
    """Rows (s, p, o) parsed from N-Triples, or from Turtle written one plain triple per line.

    Lines end at a line feed only: other line separators may occur raw inside a literal."""
    if isinstance(body, str):
        body = body.encode("utf-8")
    for number, raw in enumerate(io.BytesIO(body), 1):
        line = raw.decode("utf-8", "replace")
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        match = _NT_LINE_RE.match(line)
        if not match:
            raise ValueError("line %d is not a plain triple" % number)
        if match.group("s_iri") is not None:
            subject = ("iri", _unescape(match.group("s_iri")))
        else:
            subject = ("bnode", match.group("s_bnode"))
        if match.group("o_iri") is not None:
            obj = ("iri", _unescape(match.group("o_iri")))
        elif match.group("o_bnode") is not None:
            obj = ("bnode", match.group("o_bnode"))
        else:
            obj = ("literal", _unescape(match.group("o_lit")),
                   _unescape(match.group("dt") or ""), match.group("lang") or "")
        yield (("o", obj), ("p", ("iri", _unescape(match.group("p")))), ("s", subject))


def _unlabelled(row):
    return tuple((var, ("bnode",) if term[0] == "bnode" else term) for var, term in row)


def _digest(row):
    text = repr(row).encode("utf-8", "backslashreplace")
    return int.from_bytes(hashlib.blake2b(text, digest_size=16).digest(), "big")


def signature_of_rows(rows, answer="rows"):
    """Signature of an iterable of rows. Each hash is the sum of the per-row digests, so
    that neither the order of the rows nor the size of the answer matters for memory."""
    count = strict_sum = value_sum = set_sum = 0
    seen = set()
    for row in rows:
        values = tuple((var, value_term(term)) for var, term in row)
        value_digest = _digest(_unlabelled(values))
        count += 1
        strict_sum = (strict_sum + _digest(_unlabelled(row))) & _MASK
        value_sum = (value_sum + value_digest) & _MASK
        key = _digest(values)  # with blank node labels: distinct within this answer
        if key not in seen:
            seen.add(key)
            set_sum = (set_sum + value_digest) & _MASK
    return {
        "answer": answer,
        "rows": count,
        "distinct_rows": len(seen),
        "strict_hash": "%032x" % strict_sum,
        "value_hash": "%032x" % value_sum,
        "set_hash": "%032x" % set_sum,
    }


def _body_error(message, body):
    """A parse failure, with a note when the store itself reported a timeout in the body.

    Stores that have already sent status 200 append their error to the result. Only
    the fact is kept, not the text, which can contain result data."""
    tail = body[-400:].decode("utf-8", "replace").lower() if isinstance(body, bytes) else str(body)[-400:].lower()
    if _TIMEOUT_RE.search(tail):
        message = "%s; %s" % (message, TIMEOUT_IN_BODY)
    return {"body_error": message}


def answer_signature(form, status, content_type, body, max_bytes=DEFAULT_MAX_ANSWER_BYTES):
    """Signature of one response. ``form`` is select, ask, construct, describe or None.

    Returns {} for responses that are not 2xx. A 2xx response whose body cannot be
    read as an answer gets {"body_error": ...}: stores can report an error inside
    a response that already started with status 200. A body above ``max_bytes``
    (0 or None: no limit) is not parsed and gets {"answer_skipped": ...}."""
    if status is None or not 200 <= status < 300:
        return {}
    body = body or b""
    if max_bytes and len(body) > max_bytes:
        return {"answer_skipped": "body of %d bytes is above the limit of %d" % (len(body), max_bytes)}
    media_type = (content_type or "").split(";")[0].strip().lower()
    start = body[:64].lstrip() if isinstance(body, bytes) else body[:64].lstrip().encode("utf-8", "replace")
    try:
        if "json" in media_type or (media_type not in GRAPH_MEDIA_TYPES and start.startswith(b"{")):
            data = json.loads(body, parse_float=str)
            if not isinstance(data, dict):
                raise ValueError("the JSON body is not an object")
            if "boolean" in data and "results" not in data:
                return {"answer": "boolean", "boolean": bool(data["boolean"])}
            if not isinstance(data.get("results"), dict) or "bindings" not in data["results"]:
                raise ValueError("the JSON body has no results")
            answer = "triples" if form in ("construct", "describe") else "rows"
            return signature_of_rows(solution_rows(data), answer)
        if media_type in GRAPH_MEDIA_TYPES:
            return signature_of_rows(triple_rows(body), "triples")
        raise ValueError("unexpected content type %r" % (content_type or ""))
    except (ValueError, KeyError, TypeError, AttributeError) as exc:
        return _body_error(" ".join(str(exc).split())[:160] or exc.__class__.__name__, body)


# ---------------------------------------------------------------- errors and query traits

_TIMEOUT_RE = re.compile(r"timed out|time limit|estimated execution time|cancell?ed|cancellation", re.I)
_ECHO_MARKERS = ("SPARQL query:", '"query":', '"metadata":')


def _store_message(error):
    """The store's own words: error bodies often echo the query, whose text must not be judged."""
    text = error or ""
    for marker in _ECHO_MARKERS:
        cut = text.find(marker)
        if cut != -1:
            text = text[:cut]
    return text


def error_class(status, error, body_error=None):
    """One word for why a request did not produce a usable answer, or None if it did."""
    if status is None:
        message = error or ""
        if message.startswith("incomplete response"):
            return "incomplete"
        return "timeout" if "timed out" in message.lower() else "connection"
    if 200 <= status < 300:
        if not body_error:
            return None
        return "timeout" if TIMEOUT_IN_BODY in body_error else "invalid-body"
    if _TIMEOUT_RE.search(_store_message(error)):
        return "timeout"  # QLever answers 429 "Operation timed out", Virtuoso names its time limits
    if 300 <= status < 400:
        return "redirect"  # not followed by the replay
    if status in (401, 403):
        return "auth"
    if status == 406:
        return "not-acceptable"
    if 400 <= status < 500:
        return "rejected"
    return "server-error"


_NOISE_RE = re.compile(
    r'"""(?:[^"\\]|\\.|"(?!""))*"""|\'\'\'(?:[^\'\\]|\\.|\'(?!\'\'))*\'\'\''
    r'|"(?:[^"\\\n]|\\.)*"|\'(?:[^\'\\\n]|\\.)*\'|<[^<>\s]*>|\#[^\n]*', re.S)
_LIMIT_RE = re.compile(r"\blimit\s+(\d+)", re.I)
_OFFSET_RE = re.compile(r"\boffset\s+(\d+)", re.I)
_ORDER_RE = re.compile(r"\border\s+by\b", re.I)


def _inside_and_outer(sparql):
    """The text of a query up to its last closing brace, and what follows it:
    the solution modifiers of the query itself."""
    text = _NOISE_RE.sub(" ", sparql or "")
    split = text.rfind("}") + 1
    return text[:split], text[split:]


def own_limit(sparql):
    """The LIMIT of the query itself, with or without ORDER BY; None without one."""
    limit = _LIMIT_RE.search(_inside_and_outer(sparql)[1])
    return int(limit.group(1)) if limit else None


def own_order(sparql):
    """Whether the query itself has an ORDER BY."""
    return bool(_ORDER_RE.search(_inside_and_outer(sparql)[1]))


def result_cut(sparql):
    """How LIMIT/OFFSET without ORDER BY may cut the result of a query, or None.

    Which rows such a query returns is up to the store, so different rows are not
    an error. Returns None when the query has no LIMIT/OFFSET or orders every cut.
    Otherwise {"limit": outer LIMIT or None, "offset": outer OFFSET, "inner": bool};
    "inner" tells that a cut sits inside a subquery, where the number of rows of
    the whole query says nothing about whether it applied.

    This is a text heuristic, not a parser: the solution modifiers of the query
    itself are looked for after its last closing brace, everything before that
    counts as inside. Strings, IRIs and comments are ignored."""
    inside, outer = _inside_and_outer(sparql)
    limit, offset = _LIMIT_RE.search(outer), _OFFSET_RE.search(outer)
    outer_cut = bool(limit or offset) and not _ORDER_RE.search(outer)
    inner_cut = bool(_LIMIT_RE.search(inside) or _OFFSET_RE.search(inside)) and not _ORDER_RE.search(inside)
    if not (outer_cut or inner_cut):
        return None
    return {"limit": int(limit.group(1)) if limit else None,
            "offset": int(offset.group(1)) if offset else 0,
            "inner": inner_cut}


def at_row_limit(record):
    """The row limit of its store that may have cut the answer in a record
    short, or None.

    Virtuoso cuts the answer to a SELECT at its row limit (ResultSetMaxRows, or
    the maxrows parameter of a request) and answers HTTP 200. The replay keeps
    what the store said about that limit in the record:

      max_rows        the header X-SPARQL-MaxRows. Virtuoso 7.2 sends it with
                      a SELECT answer that has exactly as many rows as the
                      limit.
      max_rows_limit  the header X-SPARQL-MaxRows-Limit, the limit a request ran
                      with, whatever the answer; then the answer is at the limit
                      when it has that many rows.

    An answer at the limit may be cut short: the store does not say whether
    more rows were to come. Not when the query has a LIMIT of its own that is
    no higher: then the store's limit left nothing out. An ASK or a CONSTRUCT
    is not cut either; with a row limit of 1 Virtuoso sends the header with
    those too."""
    if record.get("answer") in ("boolean", "triples"):
        return None
    limit, rows = record.get("max_rows"), record.get("rows")
    if not isinstance(limit, int):
        limit = record.get("max_rows_limit")
        if not isinstance(limit, int) or not isinstance(rows, int) or rows < limit:
            return None
    elif isinstance(rows, int) and rows != limit:
        return None
    own = own_limit(record.get("sparql"))
    if own is not None and own <= limit:
        return None
    return limit


def percentile(ordered, fraction):
    """Nearest-rank percentile of an ascending list: the smallest value that at
    least ``fraction`` of the values do not exceed. The median of an even number
    of values is the lower of the two in the middle."""
    return ordered[max(0, math.ceil(fraction * len(ordered)) - 1)]
