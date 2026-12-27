# SPDX-License-Identifier: Apache-2.0
"""Settings, from environment variables."""

import ipaddress
import shutil
from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path


class ConfigError(Exception):
    pass


@dataclass(frozen=True)
class Config:
    executable: str
    host: str = "127.0.0.1"
    port: int = 8080
    token: str | None = field(default=None, repr=False)
    revision: str | None = None


def is_loopback(host: str) -> bool:
    try:
        return ipaddress.ip_address(host).is_loopback
    except ValueError:
        return host == "localhost"


def address(env: Mapping[str, str]) -> tuple[str, int]:
    host = env.get("PAP_HOST", Config.host)
    port = env.get("PAP_PORT", str(Config.port))
    if not host:
        raise ConfigError("PAP_HOST is empty")
    if not (port.isascii() and port.isdigit() and 0 < int(port) < 65536):
        raise ConfigError("PAP_PORT is not a port number")
    return host, int(port)


def _token(env: Mapping[str, str]) -> str | None:
    if file := env.get("PAP_AUTH_TOKEN_FILE"):
        try:
            token = Path(file).read_text().strip()
        except (OSError, ValueError):
            raise ConfigError("cannot read the file in PAP_AUTH_TOKEN_FILE") from None
    elif "PAP_AUTH_TOKEN" in env:
        token = env["PAP_AUTH_TOKEN"]
    else:
        return None
    if not token or not all("!" <= c <= "~" for c in token):
        raise ConfigError("the token is empty, or has spaces or characters outside ASCII")
    return token


def load(env: Mapping[str, str]) -> Config:
    host, port = address(env)
    token = _token(env)
    if token is None and not is_loopback(host):
        raise ConfigError(
            f"PAP_HOST={host} is not a loopback address: set PAP_AUTH_TOKEN_FILE or PAP_AUTH_TOKEN"
        )
    name = env.get("PAP_EXECUTABLE", "mandate-pap")
    executable = shutil.which(name)
    if executable is None:
        raise ConfigError(f"the executable '{name}' was not found: set PAP_EXECUTABLE")
    return Config(executable, host, port, token, env.get("PAP_REVISION") or None)
