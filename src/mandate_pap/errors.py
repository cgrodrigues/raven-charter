# SPDX-License-Identifier: Apache-2.0
"""The error that every part of the service answers with."""


class ServiceError(Exception):
    def __init__(self, status: int, code: str, message: str, path: str = "") -> None:
        super().__init__(code)
        self.status = status
        self.code = code
        self.message = message
        self.path = path
