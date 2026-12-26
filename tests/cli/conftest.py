# SPDX-License-Identifier: Apache-2.0
import json
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

BINARY = Path(__file__).parents[2] / "formal" / ".lake" / "build" / "bin" / "mandate-pap"

Generate = Callable[[Any], tuple[int, str]]


@pytest.fixture(scope="session")
def generate() -> Generate:
    """Run `mandate-pap generate` on a JSON value or on raw text."""
    if not BINARY.exists():
        pytest.fail(f"{BINARY} not found: run `lake build` in formal/ first")

    def run(payload: Any) -> tuple[int, str]:
        raw = payload if isinstance(payload, bytes) else json.dumps(payload).encode()
        done = subprocess.run([BINARY, "generate"], input=raw, capture_output=True, timeout=10)
        assert done.stderr == b""
        return done.returncode, done.stdout.decode()

    return run
