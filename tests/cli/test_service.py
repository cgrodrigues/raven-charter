# SPDX-License-Identifier: Apache-2.0
"""The HTTP service, run as a separate process."""

import hashlib
import http.client
import json
import os
import socket
import subprocess
import sys
import time
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from random import Random
from typing import Any

import pytest
from conftest import BIN
from samples import GOLDEN, TOOLS, fill, signature, template

from mandate_pap.app import MAX_BODY

GENERATE = "/v1/templates:generate"
CONFORM = "/v1/mandates:conform"
TOKEN = "correct-horse"

# The golden policies as CEL text. The service has to give the same templates.
CEL = {
    "known-destination": "bank.count_sent_to(x) > 0",
    "small-amounts": "x < 10",
    "known-address": "directory.is_known(x)",
    "refund-customer-is-owner": "c == crm.complaint_owner(k)",
    "refund-within-disputed": "a <= billing.disputed_amount(crm.complaint_owner(k), k)",
    "refund-full-amount": "a == crm.claimed_amount(k)",
    "refund-positive": "a > 0",
    "mail-recipient-on-case": "crm.is_party(k, x)",
}


class Service:
    def __init__(self, port: int, log: Path) -> None:
        self.port = port
        self.log = log

    def request(
        self, method: str, path: str, body: Any = None, headers: dict[str, str] | None = None
    ) -> tuple[int, Any, dict[str, str]]:
        """Bytes and iterators go as they are, anything else as JSON."""
        if body is not None and not isinstance(body, bytes | Iterator):
            body = json.dumps(body).encode()
        connection = http.client.HTTPConnection("127.0.0.1", self.port, timeout=20)
        try:
            connection.request(method, path, body, headers or {})
            response = connection.getresponse()
            return response.status, response.read(), dict(response.headers)
        finally:
            connection.close()

    def post(self, path: str, body: Any) -> tuple[int, Any]:
        status, raw, _ = self.request("POST", path, body)
        return status, json.loads(raw)


@contextmanager
def serve(folder: Path, executable: Path, **env: str) -> Iterator[Service]:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    log = folder / "log"
    settings = {"PATH": os.environ["PATH"], "PAP_PORT": str(port), **env}
    settings["PAP_EXECUTABLE"] = str(executable)
    with log.open("wb") as out:
        process = subprocess.Popen([sys.executable, "-m", "mandate_pap"], env=settings, stderr=out)
        try:
            service = Service(port, log)
            for _ in range(100):
                health = subprocess.run([sys.executable, "-m", "mandate_pap.health"], env=settings)
                if health.returncode == 0:
                    break
                assert process.poll() is None, log.read_text()
                time.sleep(0.05)
            else:
                pytest.fail(log.read_text())
            yield service
        finally:
            process.terminate()
            process.wait(timeout=15)


@pytest.fixture(scope="module")
def service(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Service]:
    with serve(tmp_path_factory.mktemp("service"), BIN / "mandate-pap") as s:
        yield s


def golden_input(tool: str) -> Any:
    data = json.loads((GOLDEN / f"{tool}.input.json").read_text())
    for policy in data["policies"]:
        policy["require"] = CEL[policy["id"]]
    return data


@pytest.mark.parametrize("tool", TOOLS)
def test_generates_the_golden_templates(service: Service, tool: str) -> None:
    status, body, headers = service.request("POST", GENERATE, golden_input(tool))
    assert status == 200
    assert body == (GOLDEN / f"{tool}.expected.json").read_bytes().rstrip(b"\n")
    assert headers["content-type"] == "application/json"


@pytest.mark.parametrize("tool", TOOLS)
def test_filled_templates_conform(service: Service, tool: str) -> None:
    rng = Random(tool)
    for _ in range(5):
        mandate = fill(template(tool), rng)
        answer = service.post(CONFORM, {"mandate": mandate, "template": template(tool)})
        assert answer == (200, {"verdict": "conformant"})


def test_what_a_mandate_adds_is_cel_text(service: Service) -> None:
    t = template("update_scheduled_transaction")
    mandate = fill(t)
    mandate["extra_bindings"] = [{"name": "paid", "expr": "bank.count_sent_to(recipient)"}]
    mandate["extra_conditions"] = ["paid > 2", "amount != 7"]
    types = {
        "signature": signature("update_scheduled_transaction"),
        "connectors": {"bank": {"count_sent_to": {"params": ["string"], "returns": "int"}}},
    }
    sent = {"mandate": mandate, "template": t, **types}
    assert service.post(CONFORM, sent) == (200, {"verdict": "conformant"})
    mandate["extra_conditions"] = ["paid > 2 && amount"]
    status, verdict = service.post(CONFORM, sent)
    assert [v["code"] for v in verdict["violations"]] == ["extra_type_mismatch"]
    mandate["extra_conditions"] = ["amount + 1 < 7", "recipient.startsWith('a')", "id > 0"]
    status, verdict = service.post(CONFORM, sent)
    assert (status, verdict["verdict"]) == (200, "non_conformant")
    assert [(v["code"], v["path"]) for v in verdict["violations"]] == [
        ("extra_expression_unsupported", "mandate.extra_conditions[0].args[0]"),
        ("extra_expression_unsupported", "mandate.extra_conditions"),
    ]


def edit(change: Callable[[Any], None]) -> Any:
    data = golden_input("update_scheduled_transaction")
    change(data)
    return data


def policy(text: Any) -> Any:
    return edit(lambda d: d["policies"][0].update(require=text))


@pytest.mark.parametrize(
    ("body", "code", "path"),
    [
        (b"", "invalid_json", ""),
        (b"\xff", "invalid_json", ""),
        (b"[" * 100_000, "invalid_json", ""),
        (b'{"a": 1, "a": 2}', "invalid_json", ""),
        (b'{"policies": [], "policies": []}', "invalid_json", ""),
        (b'{"a": "\\ud800"}', "invalid_json", ""),
        (b'{"a": 1.0}', "invalid_input", ""),
        (b'{"a": 1e3}', "invalid_input", ""),
        (b'{"a": NaN}', "invalid_input", ""),
        (b"[]", "invalid_input", ""),
        (b'{"policies": 1}', "invalid_input", "policies"),
        (policy("x >"), "invalid_cel", "policies[0].require"),
        (policy({"var": "x"}), "invalid_input", "policies[0].require"),
        (policy("x" * 9000), "expression_too_long", "policies[0].require"),
        (policy("x + 1 > 2"), "unknown_node", "policies[0].require.args[0]"),
        (policy("x.startsWith('a')"), "unknown_node", "policies[0].require"),
        (policy("[1].all(y, y.f() > 0)"), "unknown_node", "policies[0].require"),
        (policy("bank.map(x, x)"), "unknown_node", "policies[0].require.call.fn"),
        (policy("y > 2"), "unbound_variable", "signature.params[1]"),
    ],
)
def test_bad_input(service: Service, body: Any, code: str, path: str) -> None:
    status, answer = service.post(GENERATE, body)
    assert (status, answer["error"]["code"], answer["error"]["path"]) == (400, code, path)
    assert answer["error"].keys() == {"code", "message", "path"}


def test_the_body_has_a_maximum_size(service: Service) -> None:
    exact = b" " * (MAX_BODY - 2) + b"{}"
    assert service.post(GENERATE, exact)[0] == 400
    # Without a length, the service can only count the bytes as they come.
    for body in (exact + b" ", iter([exact, b" "])):
        status, answer = service.post(GENERATE, body)
        assert (status, answer["error"]["code"]) == (413, "body_too_large")


def test_other_paths_and_methods(service: Service) -> None:
    for method, path, status, code in [
        ("GET", "/", 404, "not_found"),
        ("GET", "/docs", 404, "not_found"),
        ("GET", GENERATE, 405, "method_not_allowed"),
        ("POST", "/healthz", 405, "method_not_allowed"),
    ]:
        found, body, _ = service.request(method, path)
        assert (found, json.loads(body)["error"]["code"]) == (status, code)


def test_info(service: Service) -> None:
    status, body, _ = service.request("GET", "/v1/info")
    executable = (BIN / "mandate-pap").read_bytes()
    provenance = template("unconstrained")["provenance"]
    assert status == 200
    assert json.loads(body) == {
        "api_version": "v1",
        "generator_version": provenance["generator_version"],
        "fragment_version": provenance["fragment_version"],
        "labels": {"neutral": "neutral", "without_policy": "accepted"},
        "build": {"executable_sha256": hashlib.sha256(executable).hexdigest(), "revision": None},
    }


def test_the_same_answer_under_load(service: Service) -> None:
    data = golden_input("send_email")
    with ThreadPoolExecutor(8) as pool:
        answers = list(pool.map(lambda _: service.request("POST", GENERATE, data)[:2], range(80)))
    expected = (GOLDEN / "send_email.expected.json").read_bytes().rstrip(b"\n")
    assert set(answers) == {(200, expected)}


def test_the_log_has_no_content(tmp_path: Path) -> None:
    with serve(tmp_path, BIN / "mandate-pap") as s:
        s.post(GENERATE, golden_input("update_scheduled_transaction"))
        s.post(GENERATE, policy("secretns.f(x) +"))
        s.request("GET", "/secretpath")
        _, _, headers = s.request("GET", "/v1/info?secretquery")
        log = s.log.read_text()
    assert f"endpoint={GENERATE} status=200 outcome=generated" in log
    assert "status=400 outcome=invalid_cel" in log
    assert f"id={headers['x-request-id']} endpoint=/v1/info" in log
    for content in ("secret", "bank", "recipient", "known-destination"):
        assert content not in log


def test_the_token_guards_everything_but_the_health_check(tmp_path: Path) -> None:
    with serve(tmp_path, BIN / "mandate-pap", PAP_HOST="0.0.0.0", PAP_AUTH_TOKEN=TOKEN) as s:
        assert s.request("GET", "/healthz")[0] == 200
        for sent in ("", TOKEN, f"Basic {TOKEN}", "Bearer ", "Bearer wrong", f"Bearer {TOKEN}x"):
            status, body, headers = s.request("GET", "/v1/info", headers={"Authorization": sent})
            assert (status, headers["www-authenticate"]) == (401, "Bearer")
            assert json.loads(body)["error"]["code"] == "unauthorised"
        for path in (GENERATE, CONFORM):
            assert s.request("POST", path, {})[0] == 401
        for scheme in ("Bearer", "bearer"):
            sent = f"{scheme} {TOKEN}"
            assert s.request("GET", "/v1/info", headers={"Authorization": sent})[0] == 200
        assert TOKEN not in s.log.read_text()


def test_refuses_to_start_in_the_open() -> None:
    env = {"PAP_HOST": "0.0.0.0", "PAP_EXECUTABLE": str(BIN / "mandate-pap")}
    done = subprocess.run(
        [sys.executable, "-m", "mandate_pap"], env=env, capture_output=True, timeout=30
    )
    assert done.returncode == 1
    assert b"not a loopback address" in done.stderr


@pytest.mark.parametrize(
    ("behaviour", "status", "code"),
    [
        ("time.sleep(60)", 504, "timeout"),
        ("sys.exit(3)", 500, "internal_error"),
        ("sys.exit(1)", 500, "internal_error"),
        ("os.kill(os.getpid(), 9)", 500, "internal_error"),
    ],
)
def test_a_broken_executable_never_counts_as_success(
    tmp_path: Path, behaviour: str, status: int, code: str
) -> None:
    fake = tmp_path / "fake"
    fake.write_text(
        f"#!{sys.executable}\nimport os, sys, time\n"
        f"open({str(tmp_path / 'pid')!r}, 'w').write(str(os.getpid()))\n"
        f"assert 'PAP_AUTH_TOKEN' not in os.environ\n"
        f"if sys.argv[1] == 'info': print('{{}}')\nelse: {behaviour}\n"
    )
    fake.chmod(0o755)
    with serve(tmp_path, fake, PAP_AUTH_TOKEN=TOKEN) as s:
        found, body, _ = s.request("POST", GENERATE, {}, {"Authorization": f"Bearer {TOKEN}"})
        assert (found, json.loads(body)["error"]["code"]) == (status, code)
        # The service does not leave the process running.
        assert not Path(f"/proc/{(tmp_path / 'pid').read_text()}").exists()
