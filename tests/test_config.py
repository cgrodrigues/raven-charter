# SPDX-License-Identifier: Apache-2.0
import sys
from pathlib import Path

import pytest

from mandate_pap.config import ConfigError, load

ENV = {"PAP_EXECUTABLE": sys.executable}


def test_the_default_is_loopback_without_a_token() -> None:
    config = load(ENV)
    assert (config.host, config.port, config.token) == ("127.0.0.1", 8080, None)


@pytest.mark.parametrize("host", ["127.0.0.1", "127.0.0.2", "::1", "localhost"])
def test_loopback_needs_no_token(host: str) -> None:
    assert load({**ENV, "PAP_HOST": host}).token is None


@pytest.mark.parametrize("host", ["0.0.0.0", "::", "10.0.0.1", "example.org"])
def test_any_other_address_needs_a_token(host: str) -> None:
    with pytest.raises(ConfigError, match="not a loopback"):
        load({**ENV, "PAP_HOST": host})
    assert load({**ENV, "PAP_HOST": host, "PAP_AUTH_TOKEN": "s3cret"}).token == "s3cret"


def test_the_token_file_comes_first(tmp_path: Path) -> None:
    file = tmp_path / "token"
    file.write_text("from-file\n")
    config = load({**ENV, "PAP_AUTH_TOKEN_FILE": str(file), "PAP_AUTH_TOKEN": "from-env"})
    assert config.token == "from-file"
    assert "from-file" not in repr(config)


@pytest.mark.parametrize(
    "extra",
    [
        {"PAP_HOST": ""},
        {"PAP_PORT": "http"},
        {"PAP_PORT": "0"},
        {"PAP_PORT": "65536"},
        {"PAP_AUTH_TOKEN": ""},
        {"PAP_AUTH_TOKEN": "two words"},
        {"PAP_AUTH_TOKEN": "é"},
        {"PAP_AUTH_TOKEN_FILE": "/does/not/exist", "PAP_AUTH_TOKEN": "unused"},
        {"PAP_EXECUTABLE": "/does/not/exist"},
    ],
)
def test_bad_settings(extra: dict[str, str]) -> None:
    with pytest.raises(ConfigError):
        load({**ENV, **extra})
