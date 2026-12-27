# SPDX-License-Identifier: Apache-2.0
"""Health check for the container: `python -m mandate_pap.health`."""

import http.client
import os
import sys

from mandate_pap.config import address


def main() -> None:
    host, port = address(os.environ)
    # A server that listens on every address is reached through loopback.
    host = {"0.0.0.0": "127.0.0.1", "::": "::1"}.get(host, host)
    connection = http.client.HTTPConnection(host, port, timeout=3)
    try:
        connection.request("GET", "/healthz")
        healthy = connection.getresponse().status == 200
    except OSError:
        healthy = False
    sys.exit(0 if healthy else 1)


if __name__ == "__main__":
    main()
