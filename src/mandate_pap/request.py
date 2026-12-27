# SPDX-License-Identifier: Apache-2.0
"""From a request body to the input of the Lean executable.

The only change is CEL text to syntax trees. Everything else goes through as it
is, for the executable to check.
"""

import json
import time
from collections.abc import Callable
from typing import Any

from mandate_pap.cel import to_tree
from mandate_pap.errors import ServiceError


def _unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ServiceError(400, "invalid_json", "an object has the same key twice")
    return result


def _not_an_integer(text: str) -> Any:
    raise ServiceError(400, "invalid_input", "every number must be an integer")


def _parse(body: bytes) -> Any:
    try:
        return json.loads(
            body.decode(),
            object_pairs_hook=_unique,
            parse_float=_not_an_integer,
            parse_constant=_not_an_integer,
        )
    except (ValueError, RecursionError):
        raise ServiceError(400, "invalid_json", "the body is not JSON in UTF-8") from None


def _items(value: Any, key: str) -> list[Any]:
    """A list inside an object, or nothing if the input has another shape."""
    found = value.get(key) if isinstance(value, dict) else None
    return found if isinstance(found, list) else []


def translate(command: str, body: bytes, deadline: float) -> bytes:
    """The input for a command. Gives up at the deadline, in `time.monotonic` time."""
    data = _parse(body)

    def cel(text: Any, path: str) -> Any:
        if time.monotonic() > deadline:
            raise TimeoutError
        if not isinstance(text, str):
            raise ServiceError(400, "invalid_input", "expected CEL text", path)
        return to_tree(text, path)

    _COMMANDS[command](data, cel)
    try:
        return json.dumps(data, ensure_ascii=False).encode()
    except (UnicodeEncodeError, RecursionError):
        raise ServiceError(400, "invalid_json", "the body has invalid Unicode text") from None


Cel = Callable[[Any, str], Any]


def _policies(data: Any, cel: Cel) -> None:
    for i, policy in enumerate(_items(data, "policies")):
        if isinstance(policy, dict) and "require" in policy:
            policy["require"] = cel(policy["require"], f"policies[{i}].require")


def _mandate(data: Any, cel: Cel) -> None:
    mandate = data.get("mandate") if isinstance(data, dict) else None
    conditions = _items(mandate, "extra_conditions")
    for i, text in enumerate(conditions):
        conditions[i] = cel(text, f"mandate.extra_conditions[{i}]")
    for i, binding in enumerate(_items(mandate, "extra_bindings")):
        if isinstance(binding, dict) and "expr" in binding:
            binding["expr"] = cel(binding["expr"], f"mandate.extra_bindings[{i}].expr")


_COMMANDS: dict[str, Callable[[Any, Cel], None]] = {"generate": _policies, "conform": _mandate}
