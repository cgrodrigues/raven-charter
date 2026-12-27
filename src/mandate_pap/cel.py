# SPDX-License-Identifier: Apache-2.0
"""CEL text to the syntax tree that the Lean executable reads.

This module only translates. A construct without a place in the tree becomes an
`unsupported` node, which the executable refuses.
"""

import re
from typing import Any

from celpy.celparser import CELParseError, CELParser
from celpy.celtypes import IntType
from celpy.evaluation import celstr
from lark import Token, Tree

from mandate_pap.errors import ServiceError

# Parsing takes time in proportion to the text, up to about half a second for this.
MAX_LENGTH = 8192

COMPARISONS = {
    "relation_eq": "==",
    "relation_ne": "!=",
    "relation_lt": "<",
    "relation_le": "<=",
    "relation_gt": ">",
    "relation_ge": ">=",
}

# Rules that only pass their one child on.
WRAPPERS = {
    "expr",
    "conditionalor",
    "conditionaland",
    "relation",
    "addition",
    "multiplication",
    "unary",
    "member",
    "primary",
    "paren_expr",
}

UNSUPPORTED = {
    "expr": "the conditional operator '?:'",
    "relation": "the operator 'in'",
    "addition": "arithmetic",
    "multiplication": "arithmetic",
    "unary": "arithmetic",
    "member_dot": "field access",
    "member_index": "indexing",
    "member_object": "an object",
    "map_lit": "a map",
    "ident_arg": "a function call without a connector name",
    "dot_ident_arg": "a name that starts with a dot",
    "dot_ident": "a name that starts with a dot",
}

# The strings that `cel-python` reads as CEL does. It leaves other escapes, such as `\?`,
# as they are, and it drops line breaks.
READABLE = re.compile(
    r"""(?:[^\\\n]|\\(?:[abfnrtv"'\\]|[0-3][0-7]{2}|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}))*"""
)

# Build the parser, which all calls share, when the service starts.
CELParser()


def to_tree(text: str, path: str) -> Any:
    if len(text) > MAX_LENGTH:
        raise ServiceError(
            400, "expression_too_long", f"the expression has over {MAX_LENGTH} characters", path
        )
    try:
        return _node(CELParser().parse(text))
    except CELParseError as e:
        # The line and the column are not positive when the text ends too soon.
        where = f"line {e.line}, column {e.column}" if (e.line or 0) > 0 else "the end"
        raise ServiceError(400, "invalid_cel", f"CEL syntax error at {where}", path) from None
    except RecursionError:
        raise ServiceError(
            400, "expression_too_deep", "the expression has too many nested levels", path
        ) from None


def _unsupported(what: str) -> Any:
    return {"unsupported": what}


def _op(symbol: str, *args: Any) -> Any:
    return {"op": symbol, "args": [_node(a) for a in args]}


def _node(tree: Any) -> Any:
    while len(tree.children) == 1 and tree.data in WRAPPERS:
        tree = tree.children[0]
    kids = tree.children
    match str(tree.data):
        case "literal":
            return _literal(kids[0])
        case "ident":
            return {"var": str(kids[0])}
        case "list_lit":
            items = [_node(k) for k in kids[0].children] if kids else []
            if any(i.keys().isdisjoint(("int", "bool", "string")) for i in items):
                return _unsupported("a list of anything but int, bool and string literals")
            return {"list": items}
        case "conditionalor":
            return _op("||", *kids)
        case "conditionaland":
            return _op("&&", *kids)
        case "relation" if kids[0].data in COMPARISONS:
            return _op(COMPARISONS[kids[0].data], kids[0].children[0], kids[1])
        case "unary" if kids[0].data == "unary_not":
            return _op("!", kids[1])
        case "member_dot_arg":
            return _call(kids[0], str(kids[1]), kids[2].children if len(kids) == 3 else [])
        case other:
            return _unsupported(UNSUPPORTED[other])


def _literal(token: Token) -> Any:
    match token.type:
        case "INT_LIT":
            try:
                return {"int": int(IntType(str(token)))}
            except ValueError:
                return _unsupported("an integer over 64 bits")
        case "BOOL_LIT":
            return {"bool": token == "true"}
        case "STRING_LIT" | "MLSTRING_LIT":
            if token[0] not in "rR" and not READABLE.fullmatch(token):
                return _unsupported("a string with a line break or an unknown escape")
            try:
                return {"string": str(celstr(token))}
            except ValueError:
                return _unsupported("a string with an invalid escape")
        case other:
            return _unsupported(f"a literal of type {other.removesuffix('_LIT').lower()}")


def _call(receiver: Tree[Token], fn: str, args: list[Any]) -> Any:
    nodes = [_node(a) for a in args]
    if fn == "all" and len(nodes) == 2 and nodes[0].keys() == {"var"}:
        return {"all": {"in": _node(receiver), "var": nodes[0]["var"], "body": nodes[1]}}
    connector = _node(receiver)
    if connector.keys() != {"var"}:
        return _unsupported(f"calling '{fn}' on anything but a connector")
    return {"call": {"ns": connector["var"], "fn": fn, "args": nodes}}
