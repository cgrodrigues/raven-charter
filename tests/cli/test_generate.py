# SPDX-License-Identifier: Apache-2.0
"""The `generate` command: golden files, invariants and every error code."""

import copy
import hashlib
import json
from pathlib import Path
from typing import Any

import pytest
from conftest import Generate

GOLDEN = Path(__file__).parent / "golden"
CASES = sorted(p.name.removesuffix(".input.json") for p in GOLDEN.glob("*.input.json"))


def load(name: str) -> Any:
    return json.loads((GOLDEN / f"{name}.input.json").read_text())


def template(generate: Generate, payload: Any) -> Any:
    code, out = generate(payload)
    assert code == 0, out
    return json.loads(out)


def error(generate: Generate, payload: Any) -> tuple[str, str]:
    code, out = generate(payload)
    assert code == 1, out
    body = json.loads(out)["error"]
    assert body["message"]
    return body["code"], body["path"]


def canonical(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


@pytest.mark.parametrize("name", CASES)
def test_golden(generate: Generate, name: str) -> None:
    code, out = generate((GOLDEN / f"{name}.input.json").read_bytes())
    assert code == 0
    assert out == (GOLDEN / f"{name}.expected.json").read_text()


@pytest.mark.parametrize("name", CASES)
def test_output_is_canonical_and_the_hash_covers_everything_else(
    generate: Generate, name: str
) -> None:
    _, out = generate(load(name))
    body = json.loads(out)
    assert out == canonical(body) + "\n"
    claimed = body.pop("template_hash")
    assert claimed == "sha256:" + hashlib.sha256(canonical(body).encode()).hexdigest()


def test_the_order_of_policies_does_not_matter(generate: Generate) -> None:
    payload = load("update_scheduled_transaction")
    before = generate(payload)
    payload["policies"].reverse()
    assert generate(payload) == before


def test_conditions_follow_parameter_order_then_policy_id(generate: Generate) -> None:
    payload = load("update_scheduled_transaction")
    extra = copy.deepcopy(payload["policies"][1])
    extra["id"] = "a-limit"
    payload["policies"].append(extra)
    found = [(c["param"], c["policy"]) for c in template(generate, payload)["generated_conditions"]]
    assert found == [
        ("recipient", "known-destination"),
        ("amount", "a-limit"),
        ("amount", "small-amounts"),
    ]


def test_the_bound_variable_does_not_clash_with_a_parameter(generate: Generate) -> None:
    payload = load("send_email")
    payload["signature"]["params"][0]["name"] = "r"
    conditions = template(generate, payload)["generated_conditions"]
    assert conditions[0]["cel"] == "r.all(r_1, directory.is_known(r_1))"


def test_text_outside_ascii_is_hashed_as_utf8(generate: Generate) -> None:
    payload = load("unconstrained")
    payload["signature"]["tool"] = 'olá \U0001f600 "\\\t\b\x01'
    code, out = generate(payload)
    assert code == 0
    assert out == canonical(json.loads(out)) + "\n"


def test_the_hash_is_right_at_every_padding_length(generate: Generate) -> None:
    payload = load("unconstrained")
    for length in range(1, 65):
        payload["signature"]["tool"] = "t" * length
        body = template(generate, payload)
        claimed = body.pop("template_hash")
        assert claimed == "sha256:" + hashlib.sha256(canonical(body).encode()).hexdigest()


VAR = {"var": "x"}


def nested(depth: int) -> Any:
    expr: Any = {"bool": True}
    for _ in range(depth):
        expr = {"op": "!", "args": [expr]}
    return expr


@pytest.mark.parametrize(
    ("at", "value", "code"),
    [
        # Parameters
        ("signature.params.2.label", None, "unlabelled_parameter"),
        ("signature.params.2.label", "", "unlabelled_parameter"),
        ("signature.params.2.name", "id", "duplicate_parameter"),
        ("signature.params.2.name", "in", "invalid_name"),
        ("signature.params.0.name", "bank", "name_clash"),
        ("signature.params.2.type", "list<list<string>>", "unsupported_param_type"),
        ("signature.params.2.type", "list<object>", "unsupported_param_type"),
        ("signature.params.2.type", "map<string,int>", "unsupported_param_type"),
        ("signature.params.2.type", "double", "unsupported_param_type"),
        ("signature.params.2.name", "payments[].iban", "unsupported_param_type"),
        ("signature.params.2.type", "strnig", "unknown_param_type"),
        ("signature.params.2.type", "string", "type_mismatch"),
        ("signature.params.2.colour", "red", "invalid_input"),
        # Policies
        ("policies.1.id", "known-destination", "duplicate_policy_id"),
        ("policies.1.applies_to", "neutral", "invalid_label"),
        ("policies.1.scope", "aggregate", "aggregate_policy"),
        ("policies.1.require", "x < 10", "unknown_node"),
        ("policies.1.require", {"op": "+", "args": [VAR, VAR]}, "unknown_node"),
        ("policies.1.require", {"op": "!", "args": [VAR, VAR]}, "unknown_node"),
        ("policies.1.require", {"double": 1.5}, "unknown_node"),
        (
            "policies.1.require",
            {"call": {"ns": "bank", "fn": "exists", "args": []}},
            "unknown_node",
        ),
        ("policies.1.require", nested(300), "expression_too_deep"),
        ("policies.1.require", VAR, "type_mismatch"),
        ("policies.1.require", {"op": "==", "args": [VAR, {"string": "a"}]}, "type_mismatch"),
        ("policies.1.require", {"op": "==", "args": [{"var": "y"}, VAR]}, "unbound_variable"),
        ("policies.1.require", {"op": "<", "args": [VAR, {"int": 2**63}]}, "invalid_input"),
        (
            "policies.1.require",
            {
                "op": "&&",
                "args": [
                    {"op": ">", "args": [VAR, {"int": 9}]},
                    {"op": ">", "args": [{"int": 10}, VAR]},
                ],
            },
            "contradictory_bounds",
        ),
        # Maximums
        ("maximums.max_uses", 0, "invalid_input"),
        ("maximums.max_uses", 1.5, "invalid_input"),
    ],
)
def test_errors(generate: Generate, at: str, value: Any, code: str) -> None:
    payload = load("update_scheduled_transaction")
    *parents, last = at.split(".")
    target = payload
    for key in parents:
        target = target[int(key)] if isinstance(target, list) else target[key]
    target[last] = value
    found, path = error(generate, payload)
    assert found == code
    assert path


def test_bounds_of_different_policies_can_contradict(generate: Generate) -> None:
    payload = load("update_scheduled_transaction")
    floor: Any = {"op": ">=", "args": [VAR, {"int": 10}]}
    payload["policies"].append({"id": "floor", "applies_to": "money", "var": "x", "require": floor})
    assert error(generate, payload) == ("contradictory_bounds", "signature.params[2]")
    floor["args"][1] = {"int": 9}
    assert len(template(generate, payload)["generated_conditions"]) == 3


@pytest.mark.parametrize("missing", ["policies", "signature", "maximums"])
def test_missing_section(generate: Generate, missing: str) -> None:
    payload = load("update_scheduled_transaction")
    del payload[missing]
    assert error(generate, payload)[0] == "invalid_input"


@pytest.mark.parametrize("raw", [b"", b"{", b'"\xff"'])
def test_invalid_json(generate: Generate, raw: bytes) -> None:
    assert error(generate, raw)[0] == "invalid_json"
