# SPDX-License-Identifier: Apache-2.0
"""CEL text to syntax trees, without the Lean executable."""

from typing import Any

import pytest

from mandate_pap.cel import MAX_LENGTH, to_tree
from mandate_pap.errors import ServiceError

X: Any = {"var": "x"}


def op(symbol: str, *args: Any) -> Any:
    return {"op": symbol, "args": list(args)}


@pytest.mark.parametrize(
    ("text", "tree"),
    [
        ("x", X),
        ("-5", {"int": -5}),
        ("0x1F", {"int": 31}),
        ("true", {"bool": True}),
        (r"'a\n\u00e9'", {"string": "a\né"}),
        (r"r'a\n'", {"string": r"a\n"}),
        ("[]", {"list": []}),
        ("[1, 'a']", {"list": [{"int": 1}, {"string": "a"}]}),
        ("((x))", X),
        ("x // a comment", X),
        *((f"x {s} 1", op(s, X, {"int": 1})) for s in ("==", "!=", "<", "<=", ">", ">=")),
        ("x || x && !x", op("||", X, op("&&", X, op("!", X)))),
        ("(x || x) && x", op("&&", op("||", X, X), X)),
        ("x && x && x", op("&&", op("&&", X, X), X)),
        ("a.f()", {"call": {"ns": "a", "fn": "f", "args": []}}),
        ("a.f(x, 1)", {"call": {"ns": "a", "fn": "f", "args": [X, {"int": 1}]}}),
        ("x.all(y, y)", {"all": {"in": X, "var": "y", "body": {"var": "y"}}}),
    ],
)
def test_supported(text: str, tree: Any) -> None:
    assert to_tree(text, "") == tree


@pytest.mark.parametrize(
    ("text", "what"),
    [
        ("x ? 1 : 2", "conditional"),
        ("x in [1]", "'in'"),
        ("x + 1", "arithmetic"),
        ("x * 2", "arithmetic"),
        ("-x", "arithmetic"),
        ("x.y", "field access"),
        ("x[0]", "indexing"),
        ("x{}", "object"),
        ("{'a': 1}", "map"),
        ("size(x)", "function call"),
        ("has(x.y)", "function call"),
        (".x", "dot"),
        (".f(x)", "dot"),
        ("a.b.f(x)", "calling 'f'"),
        ("'abc'.startsWith('a')", "calling 'startsWith'"),
        ("[x]", "a list"),
        ("[[1]]", "a list"),
        ("1.5", "float"),
        ("1u", "uint"),
        ("null", "null"),
        ("b'a'", "bytes"),
        ("9223372036854775808", "64 bits"),
        (r"'\U00110000'", "escape"),
        (r"'\?'", "escape"),
        (r"'\400'", "escape"),
    ],
)
def test_unsupported(text: str, what: str) -> None:
    tree = to_tree(text, "")
    assert tree.keys() == {"unsupported"}
    assert what in tree["unsupported"]


@pytest.mark.parametrize(
    ("text", "code"),
    [
        ("", "invalid_cel"),
        ("x >", "invalid_cel"),
        ("x y", "invalid_cel"),
        ("x = 1", "invalid_cel"),
        ("'a", "invalid_cel"),
        ("x" * (MAX_LENGTH + 1), "expression_too_long"),
        ("!" * (MAX_LENGTH - 1) + "x", "expression_too_deep"),
    ],
)
def test_refused(text: str, code: str) -> None:
    with pytest.raises(ServiceError) as e:
        to_tree(text, "here")
    assert (e.value.code, e.value.path) == (code, "here")


def test_parentheses_do_not_count_as_levels() -> None:
    assert to_tree("(" * 4000 + "x" + ")" * 4000, "") == X
