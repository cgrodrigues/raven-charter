# SPDX-License-Identifier: Apache-2.0
"""The gate model again, in Python. The tests compare it with the Lean one."""

from typing import Any


class EvalError(Exception):
    pass


State = dict[str, Any]


def key(ns: str, fn: str, args: list[Any]) -> str:
    return repr((ns, fn, args))


def compare(symbol: str, a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        raise EvalError
    if isinstance(a, list):
        if symbol not in ("==", "!=") or any(
            type(x) is not type(y) for x, y in zip(a, b, strict=False)
        ):
            raise EvalError
        return bool((a == b) == (symbol == "=="))
    results: dict[str, bool] = {
        "==": a == b,
        "!=": a != b,
        "<": a < b,
        "<=": a <= b,
        ">": a > b,
        ">=": a >= b,
    }
    return results[symbol]


def attempt(expr: Any, env: dict[str, Any], state: State) -> Any:
    """The value, or None for an error."""
    try:
        return evaluate(expr, env, state)
    except EvalError:
        return None


def conjunction(outcomes: list[Any]) -> bool:
    if any(o is False for o in outcomes):
        return False
    if all(o is True for o in outcomes):
        return True
    raise EvalError


def evaluate(expr: Any, env: dict[str, Any], state: State) -> Any:
    match expr:
        case {"int": v} | {"bool": v} | {"string": v}:
            return v
        case {"list": items}:
            return [evaluate(i, env, state) for i in items]
        case {"var": name}:
            if name not in env:
                raise EvalError
            return env[name]
        case {"call": {"ns": ns, "fn": fn, "args": args}}:
            found = key(ns, fn, [evaluate(a, env, state) for a in args])
            if found not in state:
                raise EvalError
            return state[found]
        case {"all": {"in": items, "var": name, "body": body}}:
            values = evaluate(items, env, state)
            if not isinstance(values, list):
                raise EvalError
            return conjunction([attempt(body, {**env, name: v}, state) for v in values])
        case {"op": "&&", "args": args}:
            return conjunction([attempt(a, env, state) for a in args])
        case {"op": "||", "args": args}:
            outcomes = [attempt(a, env, state) for a in args]
            negated = [not o if isinstance(o, bool) else None for o in outcomes]
            return not conjunction(negated)
        case {"op": "!", "args": [arg]}:
            value = evaluate(arg, env, state)
            if not isinstance(value, bool):
                raise EvalError
            return not value
        case {"op": symbol, "args": [a, b]}:
            return compare(symbol, evaluate(a, env, state), evaluate(b, env, state))
    raise AssertionError(expr)


def supplied(call: dict[str, Any], name: str) -> bool:
    return name in call and call[name] != []


def gate(mandate: Any, usage: Any, call: dict[str, Any], state: State) -> str:
    values = mandate["values"]
    if not 0 <= usage["age"] < values["validity_seconds"]:
        return "not_valid_now"
    if usage["used"] >= values["max_uses"]:
        return "max_uses_reached"
    for name, limit in values.get("max_items", {}).items():
        if isinstance(call.get(name), list) and len(call[name]) > limit:
            return "too_many_items"
    for name, limit in mandate.get("ceilings", {}).items():
        if name in call and (type(call[name]) is not int or call[name] > limit):
            return "ceiling_exceeded"
    env = dict(call)
    for binding in mandate.get("extra_bindings", []):
        value = attempt(binding["expr"], env, state)
        if value is None:
            return "binding_failed"
        env[binding["name"]] = value
    for condition in mandate["generated_conditions"]:
        if condition.get("optional") and condition["param"] not in call:
            continue
        context = condition.get("context", [])
        if context and not (
            condition["param"] in call and all(supplied(call, name) for name in context)
        ):
            return "condition_failed"
        if attempt(condition["expr"], env, state) is not True:
            return "condition_failed"
    for extra in mandate.get("extra_conditions", []):
        if attempt(extra, env, state) is not True:
            return "extra_condition_failed"
    return "approve"
