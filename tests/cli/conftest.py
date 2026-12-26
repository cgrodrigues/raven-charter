# SPDX-License-Identifier: Apache-2.0
import json
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

BIN = Path(__file__).parents[2] / "formal" / ".lake" / "build" / "bin"

Command = Callable[[Any], tuple[int, str]]


def run(binary: str, *args: str, stdin: bytes) -> tuple[int, str]:
    path = BIN / binary
    if not path.exists():
        pytest.fail(f"{path} not found: run `lake build` in formal/ first")
    done = subprocess.run([path, *args], input=stdin, capture_output=True, timeout=30)
    assert done.stderr == b""
    return done.returncode, done.stdout.decode()


def command(name: str) -> Command:
    """A `mandate-pap` command that takes a JSON value or raw bytes."""

    def call(payload: Any) -> tuple[int, str]:
        raw = payload if isinstance(payload, bytes) else json.dumps(payload).encode()
        return run("mandate-pap", name, stdin=raw)

    return call


@pytest.fixture(scope="session")
def generate() -> Command:
    return command("generate")


@pytest.fixture(scope="session")
def conform() -> Command:
    return command("conform")


@pytest.fixture(scope="session")
def gate_model() -> Callable[[list[Any]], list[str]]:
    """Run the Lean reference gate on a batch of cases."""

    def call(cases: list[Any]) -> list[str]:
        lines = "".join(json.dumps(c) + "\n" for c in cases)
        code, out = run("gate-model", stdin=lines.encode())
        assert code == 0
        return out.splitlines()

    return call
