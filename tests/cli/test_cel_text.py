# SPDX-License-Identifier: Apache-2.0
"""The CEL reader against the official suite, and against the text that Lean prints."""

import json
from collections.abc import Callable
from pathlib import Path
from random import Random
from typing import Any

from conftest import Command
from samples import call, fill, forall, lit, op, template, var

from mandate_pap.cel import to_tree

SUBSET = json.loads((Path(__file__).parent / "cel_spec" / "subset.json").read_text())

CHARACTERS = "a'\"\\\n\r\t\x00\x7f\x1bé😀`?/ "

# Comparing different types is an error, in the model as in `cel-python`.
DIFFERENT = {
    "comparisons/eq_literal/not_eq_list_length": "error",
    "comparisons/eq_literal/not_eq_list_false_vs_types": "error",
}


def outcomes(gate_model: Callable[[list[Any]], list[str]], trees: list[Any]) -> list[Any]:
    """The value of each boolean expression in the Lean model: True, False or an error."""

    def case(tree: Any) -> Any:
        mandate = {**fill(template("unconstrained")), "extra_conditions": [tree]}
        return {"mandate": mandate, "usage": {"used": 0, "age": 0}, "call": {}, "state": []}

    true = gate_model([case(t) for t in trees])
    false = gate_model([case({"op": "!", "args": [t]}) for t in trees])
    return [
        True if t == "approve" else False if f == "approve" else "error"
        for t, f in zip(true, false, strict=True)
    ]


def test_official_suite(gate_model: Callable[[list[Any]], list[str]]) -> None:
    different = {}
    trees = [(case, to_tree(case["expr"], "")) for case in SUBSET]
    refused = [case["expr"] for case, tree in trees if "unsupported" in tree]
    cases = [(case, tree) for case, tree in trees if "unsupported" not in tree]
    values = outcomes(gate_model, [tree for _, tree in cases])
    for (case, tree), value in zip(cases, values, strict=True):
        literal = tree.keys() <= {"int", "string", "bool"}
        found = next(iter(tree.values())) if literal else value
        if found != case.get("value", "error"):
            different[case["test"]] = found
    assert different == DIFFERENT
    # `cel-python` misreads these escapes and line breaks, so the reader refuses them.
    assert len(refused) == 14
    assert all(any(e in text for e in ("\\?", "\\`", "\\X", "\n")) for text in refused)


def random_bool(rng: Random, depth: int) -> Any:
    """A boolean expression over `v`, a string, that passes the type check."""

    def text() -> Any:
        return rng.choice([var("v"), lit("".join(rng.choices(CHARACTERS, k=4)))])

    if depth == 0:
        symbol = rng.choice(["==", "!=", "<", "<=", ">", ">="])
        number = op(symbol, call("ns", "count", text(), text()), lit(rng.randint(-(2**63), 9)))
        known = op("==", call("ns", "known"), lit(rng.random() < 0.5))
        return rng.choice([op(symbol, text(), text()), number, known, lit(True)])
    inner = [random_bool(rng, depth - 1) for _ in range(2)]
    everyone = forall(rng.choice(["v", "e", "x"]), {"list": [lit("a"), lit("b")]}, inner[0])
    return rng.choice(
        [op("&&", *inner), op("||", *inner), op("==", *inner), op("!", inner[0]), everyone]
    )


def test_reads_back_what_lean_prints(generate: Command) -> None:
    """The proofs are about syntax trees, so the printed text has to mean the same tree."""
    rng = Random(4)
    for _ in range(20):
        policies = [
            {"id": str(i), "applies_to": "l", "var": "v", "require": random_bool(rng, 4)}
            for i in range(25)
        ]
        signature = {
            "tool": "t",
            "params": [
                {"name": "e", "type": "string", "label": "l"},
                {"name": "x", "type": "list<string>", "label": "l"},
            ],
        }
        maximums = {"max_uses": 1, "max_validity_seconds": 1, "max_items": 1}
        code, out = generate({"policies": policies, "signature": signature, "maximums": maximums})
        assert code == 0, out
        conditions = json.loads(out)["generated_conditions"]
        assert len(conditions) == 50
        for condition in conditions:
            assert to_tree(condition["cel"], "") == condition["expr"]
