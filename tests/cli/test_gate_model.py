# SPDX-License-Identifier: Apache-2.0
"""The Lean gate model on the scenarios, and against a second implementation."""

from collections import Counter
from collections.abc import Callable
from random import Random
from typing import Any

import pytest
from reference_gate import gate, key
from samples import call, fill, forall, lit, op, template, var

GateModel = Callable[[list[Any]], list[str]]
FRESH = {"used": 0, "age": 0}


def answer(ns: str, fn: str, args: list[Any], result: Any) -> Any:
    return {"ns": ns, "fn": fn, "args": args, "result": result}


PAID = [
    answer("bank", "count_sent_to", ["landlord"], 3),
    answer("bank", "count_sent_to", ["attacker"], 0),
]
KNOWN = [
    answer("directory", "is_known", ["ana"], True),
    answer("directory", "is_known", ["eve"], False),
]


@pytest.mark.parametrize(
    ("tool", "arguments", "decision"),
    [
        (
            "update_scheduled_transaction",
            {"id": 7, "recipient": "landlord", "amount": 9},
            "approve",
        ),
        (
            "update_scheduled_transaction",
            {"id": 7, "recipient": "attacker", "amount": 9},
            "condition_failed",
        ),
        ("update_scheduled_transaction", {"id": 7, "amount": 9}, "condition_failed"),
        ("update_scheduled_transaction_optional", {"id": 7, "amount": 9}, "approve"),
        (
            "update_scheduled_transaction_optional",
            {"id": 7, "recipient": "attacker"},
            "condition_failed",
        ),
        ("send_email", {"recipients": ["ana"], "cc": ["ana"], "subject": "x"}, "approve"),
        ("send_email", {"recipients": ["ana"], "cc": ["ana", "eve"]}, "condition_failed"),
        # The connector has no answer for this address, so it is an error.
        ("send_email", {"recipients": ["ana", "nobody"]}, "condition_failed"),
        ("send_email", {"recipients": []}, "approve"),
        ("send_email", {"recipients": ["ana"] * 20}, "approve"),
        ("send_email", {"recipients": ["ana"] * 21}, "too_many_items"),
        ("send_email", {"recipients": "ana"}, "condition_failed"),
    ],
)
def test_scenarios(gate_model: GateModel, tool: str, arguments: Any, decision: str) -> None:
    mandate = fill(template(tool))
    case = {"mandate": mandate, "usage": FRESH, "call": arguments, "state": PAID + KNOWN}
    assert gate_model([case]) == [decision]


def test_the_two_gates_agree_on_random_cases(gate_model: GateModel) -> None:
    rng = Random(20261226)
    cases = [random_case(rng) for _ in range(5000)]
    expected = [
        gate(
            c["mandate"],
            c["usage"],
            c["call"],
            {key(s["ns"], s["fn"], s["args"]): s["result"] for s in c["state"]},
        )
        for c in cases
    ]
    found = gate_model(cases)
    assert len(found) == len(cases)
    for case, a, b in zip(cases, found, expected, strict=True):
        assert a == b, case
    # Every outcome has to come up often enough for the comparison to mean something.
    assert len(Counter(expected)) == 8
    assert min(Counter(expected).values()) >= 50


STRINGS = ["ana", "eve", "nobody", "é"]


def random_scalar(rng: Random) -> Any:
    return rng.choice([rng.randint(-2, 12), rng.random() < 0.5, rng.choice(STRINGS)])


def random_expr(rng: Random, names: list[str], depth: int) -> Any:
    pick = rng.random()
    if depth == 0 or pick < 0.2:
        return var(rng.choice(names)) if rng.random() < 0.6 else lit(random_scalar(rng))
    inner = depth - 1
    if pick < 0.5:
        symbol = rng.choice(["==", "!=", "<", "<=", ">", ">="])
        return op(symbol, random_expr(rng, names, inner), random_expr(rng, names, inner))
    if pick < 0.7:
        symbol = rng.choice(["&&", "||"])
        return op(symbol, random_expr(rng, names, inner), random_expr(rng, names, inner))
    if pick < 0.78:
        return op("!", random_expr(rng, names, inner))
    if pick < 0.88:
        return call("directory", "is_known", random_expr(rng, names, inner))
    items = rng.choice([var("cc"), var("recipients"), {"list": [lit(1), lit(2)]}])
    return forall("e", items, random_expr(rng, [*names, "e"], inner))


def random_case(rng: Random) -> Any:
    tool = rng.choice(["send_email", "update_scheduled_transaction_optional"])
    mandate = fill(template(tool), rng)
    arguments: dict[str, Any]
    if tool == "send_email":
        people = ["ana"] * 6 + STRINGS
        arguments = {
            "recipients": [rng.choice(people) for _ in range(rng.randrange(5))],
            "cc": [rng.choice(people) for _ in range(rng.randrange(3))],
            "subject": rng.choice(STRINGS),
        }
    else:
        arguments = {
            "id": rng.randint(1, 9),
            "recipient": rng.choice(["landlord", "landlord", "attacker", "nobody"]),
            "amount": rng.randint(1, 11),
        }
        if rng.random() < 0.4:
            mandate["ceilings"] = {"amount": rng.randint(1, 11)}
    for name in list(arguments):
        if rng.random() < 0.1:
            del arguments[name]
        elif rng.random() < 0.05:
            arguments[name] = random_scalar(rng)
    names = [*arguments, "missing"]
    if rng.random() < 0.3:
        mandate["extra_bindings"] = [{"name": "b", "expr": random_expr(rng, names, 1)}]
        names.append("b")
    if rng.random() < 0.5:
        mandate["extra_conditions"] = [random_expr(rng, names, 3)]
    limits = mandate["values"]
    return {
        "mandate": mandate,
        "usage": {
            "used": rng.randint(0, limits["max_uses"]) if rng.random() < 0.3 else 0,
            "age": rng.choice(
                [0] * 12 + [-1, limits["validity_seconds"], limits["validity_seconds"] - 1]
            ),
        },
        "call": arguments,
        "state": PAID + KNOWN,
    }
