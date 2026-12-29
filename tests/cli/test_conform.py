# SPDX-License-Identifier: Apache-2.0
"""The `conform` command: faithful mandates pass, and each departure is named."""

import json
from collections.abc import Callable
from random import Random
from typing import Any

import pytest
from conftest import Command
from samples import TOOLS, call, fill, forall, lit, op, template, var

BANK = "update_scheduled_transaction"


def verdict(conform: Command, mandate: Any, template: Any) -> list[str]:
    """The codes of the violations, empty for a conformant mandate."""
    code, out = conform({"mandate": mandate, "template": template})
    body = json.loads(out)
    if code == 0:
        assert body == {"verdict": "conformant"}
        return []
    assert code == 3, out
    assert body["verdict"] == "non_conformant"
    assert all(v["message"] and v["path"] for v in body["violations"])
    return [v["code"] for v in body["violations"]]


@pytest.mark.parametrize("name", TOOLS)
def test_a_template_filled_within_range_conforms(conform: Command, name: str) -> None:
    rng = Random(name)
    source = template(name)
    for _ in range(25):
        assert verdict(conform, fill(source, rng), source) == []


def test_a_narrower_mandate_conforms(conform: Command) -> None:
    source = template(BANK)
    mandate = fill(source)
    mandate["extra_bindings"] = [
        {"name": "owner", "expr": call("bank", "owner_of", var("id"))},
        {"name": "trusted", "expr": call("bank", "is_trusted", var("owner"))},
    ]
    mandate["extra_conditions"] = [
        op("==", var("trusted"), lit(True)),
        op(">", var("amount"), lit(0)),
    ]
    mandate["ceilings"] = {"amount": 5}
    assert verdict(conform, mandate, source) == []


def changed(at: str, value: Any) -> Callable[[Any], None]:
    def apply(mandate: Any) -> None:
        *parents, last = at.split(".")
        target = mandate
        for key in parents:
            target = target[int(key)] if isinstance(target, list) else target[key]
        target[int(last) if isinstance(target, list) else last] = value

    return apply


def binding(name: str) -> Callable[[Any], None]:
    return changed("extra_bindings", [{"name": name, "expr": lit(1)}])


ALWAYS = lit(True)
GENERATED = {"policy": "own", "param": "amount", "cel": "true", "expr": ALWAYS}


@pytest.mark.parametrize(
    ("tool", "change", "code"),
    [
        (BANK, changed("template_hash", "sha256:0"), "template_hash_mismatch"),
        (BANK, changed("tool", "send_money"), "tool_mismatch"),
        (BANK, changed("generated_conditions", []), "condition_missing"),
        (BANK, changed("generated_conditions.0.expr", ALWAYS), "condition_changed"),
        (BANK, changed("generated_conditions.0.cel", "true"), "condition_changed"),
        (BANK, changed("generated_conditions.0.optional", True), "condition_changed"),
        (BANK, lambda m: m["generated_conditions"].append(GENERATED), "condition_unexpected"),
        (BANK, binding("recipient"), "reserved_name_redefined"),
        (BANK, binding("bank"), "connector_name_redefined"),
        (
            BANK,
            changed("extra_bindings", [{"name": "a", "expr": lit(1)}] * 2),
            "duplicate_binding",
        ),
        (
            BANK,
            changed("extra_conditions", [forall("amount", call("bank", "limits"), ALWAYS)]),
            "reserved_name_redefined",
        ),
        (BANK, changed("values.max_uses", 51), "value_out_of_range"),
        (BANK, changed("values.max_uses", 0), "value_out_of_range"),
        (BANK, changed("values.validity_seconds", 7201), "value_out_of_range"),
        (BANK, changed("values.max_items", {"id": 1}), "value_unexpected"),
        (BANK, changed("ceilings", {"amuont": 5}), "value_unexpected"),
        ("send_email", changed("values.max_items.cc", 21), "value_out_of_range"),
        ("send_email", changed("values.max_items", {"cc": 1}), "value_missing"),
        (BANK, changed("effects", [{"op": "consume", "key": "id"}]), "effects_changed"),
        ("unconstrained", changed("effects", []), "effects_changed"),
        (BANK, changed("extra_conditions", ["amount < 5"]), "extra_expression_unsupported"),
        (
            BANK,
            changed("extra_conditions", [op("+", lit(1), lit(1))]),
            "extra_expression_unsupported",
        ),
        (
            BANK,
            changed("extra_bindings", [{"name": "a", "expr": {"double": 1}}]),
            "extra_expression_unsupported",
        ),
    ],
)
def test_violations(conform: Command, tool: str, change: Callable[[Any], None], code: str) -> None:
    source = template(tool)
    mandate = fill(source)
    change(mandate)
    assert set(verdict(conform, mandate, source)) == {code}


def test_every_violation_is_reported(conform: Command) -> None:
    source = template(BANK)
    mandate = fill(source)
    mandate["tool"] = "other"
    mandate["values"] = {"max_uses": 0, "validity_seconds": 0}
    assert verdict(conform, mandate, source) == [
        "tool_mismatch",
        "value_out_of_range",
        "value_out_of_range",
    ]


@pytest.mark.parametrize(
    ("at", "value"),
    [
        ("generated_conditions.0.cel", "true"),
        ("generated_conditions", []),
        ("ranges.max_uses", [1, 1000]),
        ("ranges.max_uses", [0, 50]),
        ("reserved_names", ["id"]),
        ("unconstrained", True),
        ("provenance.generator_version", "9"),
        ("template_hash", "sha256:0"),
    ],
)
def test_an_altered_template_is_never_accepted(conform: Command, at: str, value: Any) -> None:
    source = template(BANK)
    changed(at, value)(source)
    assert "template_altered" in verdict(conform, fill(source), source)


@pytest.mark.parametrize(
    ("part", "at", "value", "code"),
    [
        ("template", "provenance.fragment_version", "0", "unsupported_fragment"),
        ("mandate", "values.max_uses", "50", "invalid_input"),
        ("mandate", "colour", "red", "invalid_input"),
    ],
)
def test_errors(conform: Command, part: str, at: str, value: Any, code: str) -> None:
    source = template(BANK)
    payload = {"template": source, "mandate": fill(source)}
    changed(at, value)(payload[part])
    status, out = conform(payload)
    assert status == 1
    assert json.loads(out)["error"]["code"] == code
