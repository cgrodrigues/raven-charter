# SPDX-License-Identifier: Apache-2.0
"""Run the service: `python -m mandate_pap`."""

import logging
import os
import subprocess
import sys

import uvicorn

from mandate_pap.app import create_app
from mandate_pap.config import ConfigError, load


def main() -> None:
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    try:
        config = load(os.environ)
        app = create_app(config)
    except ConfigError as e:
        sys.exit(f"mandate-pap: {e}")
    except (OSError, ValueError, subprocess.SubprocessError):
        sys.exit("mandate-pap: the executable in PAP_EXECUTABLE does not work")
    uvicorn.run(
        app,
        host=config.host,
        port=config.port,
        access_log=False,
        server_header=False,
        proxy_headers=False,
        lifespan="off",
        ws="none",
        limit_concurrency=64,
        timeout_graceful_shutdown=10,
    )


if __name__ == "__main__":
    main()
