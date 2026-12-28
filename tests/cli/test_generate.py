# SPDX-License-Identifier: Apache-2.0
"""The `generate` command: golden files, invariants and every error code."""

import copy
import hashlib
import json
from pathlib import Path
from typing import Any

import pytest
from conftest import Command

GOLDEN = Path(__file__).parent / "golden"
CASES = sorted(p.name.removesuffix(".input.json") for p in GOLDEN.glob("*.input.json"))


def load(name: str) -> Any:
    return json.loads((GOLDEN / f"{name}.input.json").read_text())


def template(generate: Command, payload: Any) -> Any:
    code, out = generate(payload)
    assert code == 0, out
    return json.loads(out)


def error(generate: Command, payload: Any) -> tuple[str, str]:
    code, out = generate(payload)
    assert code == 1, out
    body = json.loads(out)["error"]
    assert body["message"]
    return body["code"], body["path"]


def canonical(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


@pytest.mark.parametrize("name", CASES)
def test_golden(generate: Command, name: str) -> None:
    code, out = generate((GOLDEN / f"{name}.input.json").read_bytes())
    assert code == 0
    assert out == (GOLDEN / f"{name}.expected.json").read_text()


@pytest.mark.parametrize("name", CASES)
def test_output_is_canonical_and_the_hash_covers_everything_else(
    generate: Command, name: str
) -> None:
    _, out = generate(load(name))
    body = json.loads(out)
    assert out == canonical(body) + "\n"
    claimed = body.pop("template_hash")
    assert claimed == "sha256:" + hashlib.sha256(canonical(body).encode()).hexdigest()


def test_the_order_of_policies_does_not_matter(generate: Command) -> None:
    payload = load("update_scheduled_transaction")
    before = generate(payload)
    payload["policies"].reverse()
    assert generate(payload) == before


def test_conditions_follow_parameter_order_then_policy_id(generate: Command) -> None:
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


def test_the_bound_variable_does_not_clash_with_a_parameter(generate: Command) -> None:
    payload = load("send_email")
    payload["signature"]["params"][0]["name"] = "r"
    conditions = template(generate, payload)["generated_conditions"]
    assert conditions[0]["cel"] == "r.all(r_1, directory.is_known(r_1))"


def test_text_outside_ascii_is_hashed_as_utf8(generate: Command) -> None:
    payload = load("unconstrained")
    payload["signature"]["tool"] = 'olá \U0001f600 "\\\t\b\x01'
    code, out = generate(payload)
    assert code == 0
    assert out == canonical(json.loads(out)) + "\n"


def test_the_hash_is_right_at_every_padding_length(generate: Command) -> None:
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
def test_errors(generate: Command, at: str, value: Any, code: str) -> None:
    payload = load("update_scheduled_transaction")
    *parents, last = at.split(".")
    target = payload
    for key in parents:
        target = target[int(key)] if isinstance(target, list) else target[key]
    target[last] = value
    found, path = error(generate, payload)
    assert found == code
    assert path


def test_bounds_of_different_policies_can_contradict(generate: Command) -> None:
    payload = load("update_scheduled_transaction")
    floor: Any = {"op": ">=", "args": [VAR, {"int": 10}]}
    payload["policies"].append({"id": "floor", "applies_to": "money", "var": "x", "require": floor})
    assert error(generate, payload) == ("contradictory_bounds", "signature.params[2]")
    floor["args"][1] = {"int": 9}
    assert len(template(generate, payload)["generated_conditions"]) == 3


@pytest.mark.parametrize("missing", ["policies", "signature", "maximums"])
def test_missing_section(generate: Command, missing: str) -> None:
    payload = load("update_scheduled_transaction")
    del payload[missing]
    assert error(generate, payload)[0] == "invalid_input"


@pytest.mark.parametrize("raw", [b"", b"{", b'"\xff"'])
def test_invalid_json(generate: Command, raw: bytes) -> None:
    assert error(generate, raw)[0] == "invalid_json"


# Policies with context: `with` names other parameters of the same call.


def conditions(generate: Command, payload: Any) -> list[tuple[str, str, list[str], str]]:
    return [
        (c["policy"], c["param"], c.get("context", []), c["cel"])
        for c in template(generate, payload)["generated_conditions"]
    ]


def test_a_policy_with_context_reads_the_parameters_with_its_labels(generate: Command) -> None:
    assert conditions(generate, load("grant_credit")) == [
        ("refund-positive", "amount", [], "amount > 0"),
        (
            "refund-customer-is-owner",
            "amount",
            ["customer_id", "complaint_id"],
            "customer_id == crm.complaint_owner(complaint_id)",
        ),
        (
            "refund-full-amount",
            "amount",
            ["complaint_id"],
            "amount == crm.claimed_amount(complaint_id)",
        ),
        (
            "refund-within-disputed",
            "amount",
            ["complaint_id"],
            "amount <= billing.disputed_amount(crm.complaint_owner(complaint_id), complaint_id)",
        ),
    ]


def test_a_variable_may_have_the_name_of_another_parameter(generate: Command) -> None:
    payload = load("grant_credit")
    payload["policies"] = [
        {
            "id": "swapped",
            "applies_to": "credit_amount",
            "var": "complaint_id",
            "with": {"amount": "complaint"},
            "require": {
                "op": "==",
                "args": [
                    {"var": "complaint_id"},
                    {"call": {"ns": "crm", "fn": "claimed_amount", "args": [{"var": "amount"}]}},
                ],
            },
        }
    ]
    assert conditions(generate, payload) == [
        ("swapped", "amount", ["complaint_id"], "amount == crm.claimed_amount(complaint_id)")
    ]


def test_two_parameters_with_one_label_give_a_condition_each(generate: Command) -> None:
    payload = load("grant_credit")
    payload["policies"] = [p for p in payload["policies"] if p["id"] == "refund-full-amount"]
    payload["signature"]["params"].append(
        {"name": "other_id", "type": "string", "label": "complaint"}
    )
    assert conditions(generate, payload) == [
        (
            "refund-full-amount",
            "amount",
            ["complaint_id"],
            "amount == crm.claimed_amount(complaint_id)",
        ),
        ("refund-full-amount", "amount", ["other_id"], "amount == crm.claimed_amount(other_id)"),
    ]


def test_lists_are_lifted_and_an_optional_parameter_is_marked(generate: Command) -> None:
    body = template(generate, load("send_digest"))
    assert [
        (c["param"], c.get("optional", False), c["cel"]) for c in body["generated_conditions"]
    ] == [
        ("to", False, "to.all(r, case_ids.all(r_1, crm.is_party(r_1, r)))"),
        ("cc", True, "cc.all(r, case_ids.all(r_1, crm.is_party(r_1, r)))"),
        ("bcc", True, "bcc.all(r, case_ids.all(r_1, crm.is_party(r_1, r)))"),
    ]
    assert sorted(body["ranges"]["max_items"]) == ["bcc", "case_ids", "cc", "to"]


def test_a_tool_with_only_the_context_label_is_not_affected(generate: Command) -> None:
    payload = load("grant_credit")
    payload["signature"] = {
        "tool": "close_complaint",
        "params": [{"name": "complaint_id", "type": "string", "label": "complaint"}],
    }
    body = template(generate, payload)
    assert body["generated_conditions"] == []
    assert body["unconstrained"] is True


def test_policies_without_context_keep_their_template(generate: Command) -> None:
    """Adding `with: {}` changes nothing, and neither does the new decoder."""
    payload = load("update_scheduled_transaction")
    before = generate(payload)
    for policy in payload["policies"]:
        policy["with"] = {}
    assert generate(payload) == before


def test_the_order_of_policies_with_context_does_not_matter(generate: Command) -> None:
    payload = load("grant_credit")
    before = generate(payload)
    payload["policies"].reverse()
    assert generate(payload) == before


OWNER = 0  # refund-customer-is-owner, with {c: customer, k: complaint}
FULL = 2  # refund-full-amount, with {k: complaint}


@pytest.mark.parametrize(
    ("at", "value", "code"),
    [
        # The tool has the amount, but not what the policy needs to know about it.
        ("signature.params.0.label", "neutral", "incomplete_policy"),
        ("signature.params.2.label", "neutral", "incomplete_policy"),
        (f"policies.{FULL}.with", {"a": "complaint"}, "duplicate_variable"),
        (f"policies.{FULL}.with", {"k": "credit_amount"}, "duplicate_label"),
        (f"policies.{OWNER}.with", {"c": "complaint", "k": "complaint"}, "duplicate_label"),
        (f"policies.{FULL}.with", {"k": "neutral"}, "invalid_label"),
        (f"policies.{FULL}.with", {"k": ""}, "invalid_label"),
        (f"policies.{FULL}.with", {"in": "complaint"}, "invalid_name"),
        (f"policies.{FULL}.with", ["k"], "invalid_input"),
        (f"policies.{FULL}.with", {"k": 1}, "invalid_input"),
        (f"policies.{FULL}.with", {}, "unbound_variable"),
        # `a` is an integer and `k` a string.
        (
            f"policies.{FULL}.require",
            {"op": "==", "args": [{"var": "a"}, {"var": "k"}]},
            "type_mismatch",
        ),
        (f"policies.{FULL}.require", {"var": "k"}, "type_mismatch"),
        ("signature.params.0.name", "crm", "name_clash"),
    ],
)
def test_errors_with_context(generate: Command, at: str, value: Any, code: str) -> None:
    payload = load("grant_credit")
    *parents, last = at.split(".")
    target = payload
    for key in parents:
        target = target[int(key)] if isinstance(target, list) else target[key]
    target[last] = value
    found, path = error(generate, payload)
    assert found == code
    assert path
