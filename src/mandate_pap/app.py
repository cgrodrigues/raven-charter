# SPDX-License-Identifier: Apache-2.0
"""The HTTP service: authentication, limits, and one run of the executable per request."""

import asyncio
import hashlib
import hmac
import json
import logging
import os
import subprocess
import time
import uuid
from collections.abc import Awaitable, Callable
from pathlib import Path
from typing import Any

from starlette.applications import Starlette
from starlette.exceptions import HTTPException
from starlette.requests import ClientDisconnect, Request
from starlette.responses import Response
from starlette.routing import Route

from mandate_pap.config import Config
from mandate_pap.errors import ServiceError
from mandate_pap.request import translate

MAX_BODY = 256 * 1024
TIMEOUT = 5.0

log = logging.getLogger("mandate_pap")

# What an endpoint gives back: the body, and the outcome for the log.
Answer = tuple[bytes, str]


def _reply(body: bytes, status: int, request_id: str) -> Response:
    headers = {"X-Request-Id": request_id}
    if status == 401:
        headers["WWW-Authenticate"] = "Bearer"
    return Response(body, status, headers, "application/json")


def _error_body(code: str, message: str, path: str) -> bytes:
    return json.dumps({"error": {"code": code, "message": message, "path": path}}).encode()


async def _read(request: Request) -> bytes:
    body = bytearray()
    async for chunk in request.stream():
        body += chunk
        if len(body) > MAX_BODY:
            raise ServiceError(413, "body_too_large", f"the body has over {MAX_BODY} bytes")
    return bytes(body)


def create_app(config: Config) -> Starlette:
    version = json.loads(
        subprocess.run(
            [config.executable, "info"], env={}, capture_output=True, check=True, timeout=TIMEOUT
        ).stdout
    )
    info = json.dumps(
        {
            "api_version": "v1",
            **version,
            "labels": {"neutral": "neutral", "without_policy": "accepted"},
            "build": {
                "executable_sha256": hashlib.sha256(
                    Path(config.executable).read_bytes()
                ).hexdigest(),
                "revision": config.revision,
            },
        }
    ).encode()
    slots = asyncio.Semaphore(os.cpu_count() or 1)
    expected = f"Bearer {config.token}".encode() if config.token else None

    def authorise(request: Request) -> None:
        if expected is None:
            return
        sent = request.headers.get("authorization", "").encode("latin-1")
        # The name of the scheme is not case-sensitive.
        if sent[:7].lower() == b"bearer ":
            sent = b"Bearer " + sent[7:]
        if not hmac.compare_digest(sent, expected):
            raise ServiceError(401, "unauthorised", "a valid bearer token is required")

    async def execute(command: str, data: bytes) -> Answer:
        process = await asyncio.create_subprocess_exec(
            config.executable,
            command,
            env={},
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        )
        try:
            out, _ = await process.communicate(data)
        finally:
            if process.returncode is None:
                process.kill()
                await process.wait()
        out = out.removesuffix(b"\n")
        match command, process.returncode:
            case "generate", 0:
                return out, "generated"
            case "conform", 0:
                return out, "conformant"
            case "conform", 3:
                return out, "non_conformant"
            case _, 1 if out.startswith(b'{"error":'):
                raise ServiceError(400, **json.loads(out)["error"])
            case _:
                raise RuntimeError(f"the executable exited with {process.returncode}")

    def run(command: str) -> Callable[[Request], Awaitable[Answer]]:
        async def handler(request: Request) -> Answer:
            deadline = time.monotonic() + TIMEOUT
            async with asyncio.timeout(TIMEOUT):
                body = await _read(request)
                async with slots:
                    data = await asyncio.to_thread(translate, command, body, deadline)
                    return await execute(command, data)

        return handler

    async def show_info(request: Request) -> Answer:
        return info, "ok"

    def endpoint(path: str, method: str, handler: Callable[[Request], Awaitable[Answer]]) -> Route:
        async def handle(request: Request) -> Response:
            start = time.monotonic()
            request_id = uuid.uuid4().hex
            status = 200
            try:
                authorise(request)
                body, outcome = await handler(request)
            except ServiceError as e:
                status, outcome = e.status, e.code
                body = _error_body(e.code, e.message, e.path)
            except TimeoutError:
                status, outcome = 504, "timeout"
                body = _error_body(outcome, f"the request took over {TIMEOUT:g} seconds", "")
            except ClientDisconnect:
                status, outcome = 400, "client_disconnected"
                body = _error_body(outcome, "the client closed the connection", "")
            except Exception as e:
                # Only the type: the message could hold part of the request.
                log.error("id=%s endpoint=%s exception=%s", request_id, path, type(e).__name__)
                status, outcome = 500, "internal_error"
                body = _error_body(outcome, "the service failed: see its log", "")
            log.info(
                "id=%s endpoint=%s status=%d outcome=%s duration_ms=%d",
                request_id,
                path,
                status,
                outcome,
                (time.monotonic() - start) * 1000,
            )
            return _reply(body, status, request_id)

        return Route(path, handle, methods=[method])

    async def healthz(request: Request) -> Response:
        return Response(b'{"status": "ok"}', media_type="application/json")

    async def http_error(request: Request, exc: Exception) -> Response:
        assert isinstance(exc, HTTPException)
        code = {404: "not_found", 405: "method_not_allowed"}.get(exc.status_code, "http_error")
        response = _reply(_error_body(code, str(exc.detail), ""), exc.status_code, uuid.uuid4().hex)
        response.headers.update(exc.headers or {})
        return response

    handlers: dict[Any, Any] = {HTTPException: http_error}
    return Starlette(
        routes=[
            endpoint("/v1/templates:generate", "POST", run("generate")),
            endpoint("/v1/mandates:conform", "POST", run("conform")),
            endpoint("/v1/info", "GET", show_info),
            Route("/healthz", healthz, methods=["GET"]),
        ],
        exception_handlers=handlers,
    )
