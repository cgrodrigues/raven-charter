# SPDX-License-Identifier: Apache-2.0
"""Shared inputs: golden files, and mandates filled in from a template."""

import copy
import json
from pathlib import Path
from random import Random
from typing import Any

GOLDEN = Path(__file__).parent / "golden"
TOOLS = sorted(p.name.removesuffix(".input.json") for p in GOLDEN.glob("*.input.json"))


def template(name: str) -> Any:
    return json.loads((GOLDEN / f"{name}.expected.json").read_text())


def signature(name: str) -> Any:
    return json.loads((GOLDEN / f"{name}.input.json").read_text())["signature"]


def fill(template: Any, rng: Random | None = None) -> Any:
    """A mandate with every value inside its range: the maximum, or a random one."""

    def pick(bounds: list[int]) -> int:
        return rng.randint(*bounds) if rng else bounds[1]

    ranges = template["ranges"]
    values: dict[str, Any] = {k: pick(ranges[k]) for k in ("max_uses", "validity_seconds")}
    if "max_items" in ranges:
        values["max_items"] = {k: pick(v) for k, v in ranges["max_items"].items()}
    return copy.deepcopy(
        {
            "tool": template["tool"],
            "template_hash": template["template_hash"],
            "generated_conditions": template["generated_conditions"],
            "values": values,
            "effects": template["effects"],
        }
    )


def var(name: str) -> Any:
    return {"var": name}


def lit(value: bool | int | str) -> Any:
    kind = {bool: "bool", int: "int", str: "string"}[type(value)]
    return {kind: value}


def op(symbol: str, *args: Any) -> Any:
    return {"op": symbol, "args": list(args)}


def call(ns: str, fn: str, *args: Any) -> Any:
    return {"call": {"ns": ns, "fn": fn, "args": list(args)}}


def forall(name: str, items: Any, body: Any) -> Any:
    return {"all": {"in": items, "var": name, "body": body}}
