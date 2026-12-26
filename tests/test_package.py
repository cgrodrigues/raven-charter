# SPDX-License-Identifier: Apache-2.0
import tomllib
from pathlib import Path

import mandate_pap


def test_version_is_the_one_in_pyproject() -> None:
    pyproject = Path(__file__).parents[1] / "pyproject.toml"
    declared = tomllib.loads(pyproject.read_text())["project"]["version"]
    assert mandate_pap.__version__ == declared
