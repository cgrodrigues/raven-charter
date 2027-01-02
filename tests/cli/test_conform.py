# SPDX-License-Identifier: Apache-2.0
"""The `conform` command: faithful mandates pass, and each departure is named."""

import copy
import json
from collections.abc import Callable
from random import Random
from typing import Any

import pytest
from conftest import Command
from samples import TOOLS, call, fill, forall, lit, op, signature, template, var

BANK = "update_scheduled_transaction"
MAIL = "send_email"
CONNECTORS = {
    "bank": {
        "owner_of": {"params": ["int"], "returns": "string"},
        "is_trusted": {"params": ["string"], "returns": "bool"},
        "limits": {"params": [], "returns": "list<int>"},
    },
    "crm": {"cases": {"params": ["string", "int"], "returns": "list<string>"}},
}


def verdict(
    conform: Command, mandate: Any, template: Any, types: dict[str, Any] | None = None
) -> list[str]:
    """The codes of the violations, empty for a conformant mandate."""
    code, out = conform({"mandate": mandate, "template": template, **(types or {})})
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
    assert verdict(conform, mandate, source, types_for(BANK)) == []


def types_for(tool: str) -> dict[str, Any]:
    return {"signature": signature(tool), "connectors": CONNECTORS}


def with_extras(tool: str, conditions: list[Any], **bindings: Any) -> tuple[Any, Any]:
    source = template(tool)
    mandate = fill(source)
    mandate["extra_bindings"] = [{"name": n, "expr": e} for n, e in bindings.items()]
    mandate["extra_conditions"] = conditions
    return mandate, source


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
    assert set(verdict(conform, mandate, source, types_for(tool))) == {code}


def strings(*values: bool | int | str) -> Any:
    return {"list": [lit(v) for v in values]}


@pytest.mark.parametrize(
    "extra",
    [
        # Lists with elements of different types.
        op("!=", strings(False), strings("")),
        op("==", var("recipients"), strings(1)),
        op("==", strings("a", 1), strings("a", 1)),
        # Equality of scalars of different types.
        op("!=", lit(False), lit(2)),
        op("==", var("subject"), lit(True)),
        op("==", var("subject"), var("recipients")),
        # Order between different types, and of lists, which have none.
        op("<=", lit(False), lit(9)),
        op("<", var("recipients"), var("recipients")),
        # An operand that is not a bool.
        op("&&", var("subject"), lit(True)),
        op("||", lit(False), lit(3)),
        op("!", lit(1)),
        # Also where evaluation would not look.
        op("||", lit(True), op("==", lit(1), lit("a"))),
        forall("e", var("recipients"), op("==", var("e"), lit(1))),
        forall("e", var("subject"), lit(True)),
        forall("e", var("recipients"), var("e")),
        # What a connector takes and returns.
        call("bank", "is_trusted", lit(1)),
        call("bank", "is_trusted"),
        op("==", call("bank", "owner_of", lit(1)), lit(1)),
        op("==", call("bank", "limits"), var("recipients")),
        # Not a condition.
        var("subject"),
    ],
)
def test_a_mistyped_extra_condition_does_not_conform(conform: Command, extra: Any) -> None:
    mandate, source = with_extras(MAIL, [extra])
    assert verdict(conform, mandate, source, types_for(MAIL)) == ["extra_type_mismatch"]


@pytest.mark.parametrize(
    "extra",
    [
        op("==", var("recipients"), strings()),
        op("==", strings(), strings()),
        op("!=", strings(1), strings(1, 2)),
        op("<", lit(False), lit(True)),
        op("==", call("crm", "cases", var("subject"), lit(1)), var("cc")),
        forall("n", call("bank", "limits"), op(">", var("n"), lit(0))),
    ],
)
def test_a_well_typed_extra_condition_conforms(conform: Command, extra: Any) -> None:
    mandate, source = with_extras(MAIL, [extra])
    assert verdict(conform, mandate, source, types_for(MAIL)) == []


def test_a_binding_has_the_type_of_its_expression(conform: Command) -> None:
    owner = call("bank", "owner_of", lit(1))
    good, source = with_extras(MAIL, [op("==", var("b"), var("subject"))], a=owner, b=var("a"))
    assert verdict(conform, good, source, types_for(MAIL)) == []
    bad, _ = with_extras(MAIL, [op("==", var("b"), lit(1))], a=owner, b=var("a"))
    assert verdict(conform, bad, source, types_for(MAIL)) == ["extra_type_mismatch"]


@pytest.mark.parametrize("symbol", ["==", "<"])
def test_a_mistyped_binding_is_reported_once(conform: Command, symbol: str) -> None:
    mandate, source = with_extras(
        MAIL, [op(symbol, var("b"), lit(1))], b=op("&&", var("subject"), lit(True))
    )
    _, out = conform({"mandate": mandate, "template": source, **types_for(MAIL)})
    [found] = json.loads(out)["violations"]
    assert found["code"] == "extra_type_mismatch"
    assert found["path"] == "mandate.extra_bindings[0].expr"


@pytest.mark.parametrize("name", ["bank", "crm", "directory"])
def test_a_connector_is_not_a_value(conform: Command, name: str) -> None:
    """Declared by the host, or called by the template or by an extra."""
    mandate, source = with_extras(MAIL, [op("==", var(name), var(name))])
    assert verdict(conform, mandate, source, types_for(MAIL)) == ["connector_used_as_value"]


def test_a_name_without_a_value_does_not_conform(conform: Command) -> None:
    mandate, source = with_extras(
        MAIL, [op("==", var("nothing"), lit(1))], a=var("later"), later=lit(1)
    )
    assert verdict(conform, mandate, source, types_for(MAIL)) == ["extra_name_unknown"] * 2


@pytest.mark.parametrize(
    ("extra", "missing"),
    [
        (op("==", var("subject"), lit("a")), "signature"),
        (call("bank", "is_trusted", lit("a")), "connectors"),
        (call("bank", "other"), None),
        (call("other", "is_trusted"), None),
    ],
)
def test_an_extra_of_unknown_type_does_not_conform(
    conform: Command, extra: Any, missing: str | None
) -> None:
    mandate, source = with_extras(MAIL, [extra])
    types = {k: v for k, v in types_for(MAIL).items() if k != missing}
    assert verdict(conform, mandate, source, types) == ["extra_type_unknown"]


def test_the_signature_must_be_that_of_the_template(conform: Command) -> None:
    mandate, source = with_extras(MAIL, [op("==", var("subject"), lit(1))])
    other = signature(MAIL)
    next(p for p in other["params"] if p["name"] == "subject")["type"] = "int"
    types = {"signature": other, "connectors": CONNECTORS}
    assert verdict(conform, mandate, source, types) == ["signature_mismatch"]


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
        ("connectors", "bank.limits.returns", "double", "unsupported_param_type"),
        ("connectors", "bank.limits.colour", "red", "invalid_input"),
        ("signature", "params.0.type", "strin", "unknown_param_type"),
    ],
)
def test_errors(conform: Command, part: str, at: str, value: Any, code: str) -> None:
    source = template(BANK)
    payload = copy.deepcopy({"template": source, "mandate": fill(source), **types_for(BANK)})
    changed(at, value)(payload[part])
    status, out = conform(payload)
    assert status == 1
    assert json.loads(out)["error"]["code"] == code
