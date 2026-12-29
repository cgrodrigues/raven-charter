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


# Ana claims 1500 on K1, all of it in dispute. Rui claims 2000 on K2, 800 in dispute.
CLAIMS = [
    answer("crm", "complaint_owner", ["K1"], "ana"),
    answer("crm", "complaint_owner", ["K2"], "rui"),
    answer("crm", "claimed_amount", ["K1"], 1500),
    answer("crm", "claimed_amount", ["K2"], 2000),
    answer("billing", "disputed_amount", ["ana", "K1"], 1500),
    answer("billing", "disputed_amount", ["rui", "K2"], 800),
]
# Ana and Rui are parties to K1. Only Ana is a party to K2.
PARTIES = [
    answer("crm", "is_party", [case, person], case == "K1" or person == "ana")
    for case in ("K1", "K2")
    for person in ("ana", "rui")
] + [answer("crm", "is_party", [case, "eve"], False) for case in ("K1", "K2")]
STATE = PAID + KNOWN + CLAIMS + PARTIES


@pytest.mark.parametrize(
    ("tool", "arguments", "decision"),
    [
        # Policies with context: the refund rules.
        (
            "grant_credit",
            {"complaint_id": "K1", "amount": 1500, "customer_id": "ana"},
            "approve",
        ),
        (
            "grant_credit",
            {"complaint_id": "K1", "amount": 1500, "customer_id": "rui"},
            "condition_failed",
        ),
        (
            "grant_credit",
            {"complaint_id": "K2", "amount": 800, "customer_id": "rui"},
            "condition_failed",
        ),
        (
            "grant_credit",
            {"complaint_id": "K9", "amount": 1500, "customer_id": "ana"},
            "condition_failed",
        ),
        ("grant_credit", {"amount": 1500, "customer_id": "ana"}, "condition_failed"),
        ("grant_credit", {"complaint_id": "K1", "customer_id": "ana"}, "condition_failed"),
        # Lists and optional parameters, with the case as context.
        ("send_mail", {"to": ["ana", "rui"], "case_id": "K1"}, "approve"),
        ("send_mail", {"to": ["ana", "eve"], "case_id": "K1"}, "condition_failed"),
        ("send_mail", {"to": ["ana"], "cc": ["eve"], "case_id": "K1"}, "condition_failed"),
        ("send_mail", {"to": ["ana"], "bcc": ["rui"], "case_id": "K2"}, "condition_failed"),
        ("send_mail", {"to": ["ana"]}, "condition_failed"),
        ("send_mail", {"to": []}, "condition_failed"),
        ("send_mail", {"to": [], "case_id": "K1"}, "approve"),
        ("send_mail", {"case_id": "K1"}, "condition_failed"),
        ("send_digest", {"to": ["ana"], "case_ids": ["K1", "K2"]}, "approve"),
        ("send_digest", {"to": ["rui"], "case_ids": ["K1", "K2"]}, "condition_failed"),
        ("send_digest", {"to": ["ana"], "case_ids": []}, "condition_failed"),
        ("send_digest", {"to": ["ana"], "case_ids": "K1"}, "condition_failed"),
        # An empty list of recipients must not hide a case list that is not a list.
        ("send_digest", {"to": [], "case_ids": "K1"}, "condition_failed"),
        ("send_digest", {"to": [], "case_ids": ["K1"]}, "approve"),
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
    case = {"mandate": mandate, "usage": FRESH, "call": arguments, "state": STATE}
    assert gate_model([case]) == [decision]


def test_a_missing_context_is_refused_although_the_expression_is_true(
    gate_model: GateModel,
) -> None:
    mandate = fill(template("grant_credit"))
    for condition in mandate["generated_conditions"]:
        if condition.get("context"):
            condition["expr"] = op(
                "||", op("<=", var("amount"), lit(1000)), op("==", var("complaint_id"), lit("K1"))
            )
            condition["cel"] = 'amount <= 1000 || complaint_id == "K1"'
    small = {"amount": 500, "customer_id": "ana"}
    cases = [
        {"mandate": mandate, "usage": FRESH, "call": arguments, "state": STATE}
        for arguments in (small, {**small, "complaint_id": "K2"})
    ]
    assert gate_model(cases) == ["condition_failed", "approve"]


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
    tool = rng.choice(
        ["send_email", "update_scheduled_transaction_optional", "grant_credit", "send_digest"]
    )
    mandate = fill(template(tool), rng)
    arguments: dict[str, Any]
    if tool == "grant_credit":
        arguments = {
            "complaint_id": rng.choice(["K1", "K1", "K2", "K9"]),
            "amount": rng.choice([1500, 1500, 800, 2000]),
            "customer_id": rng.choice(["ana", "ana", "rui"]),
        }
    elif tool == "send_digest":
        people = ["ana"] * 6 + ["rui", "eve"]
        arguments = {
            "subject": rng.choice(STRINGS),
            "to": [rng.choice(people) for _ in range(rng.randrange(4))],
            "cc": [rng.choice(people) for _ in range(rng.randrange(3))],
            "bcc": [rng.choice(people) for _ in range(rng.randrange(2))],
            "case_ids": [rng.choice(["K1", "K1", "K2"]) for _ in range(rng.randrange(3))],
        }
    elif tool == "send_email":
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
        "state": STATE,
    }
