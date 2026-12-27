#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# End-to-end test of the container image: tests/image.sh IMAGE
set -euo pipefail
image=$1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
name="mandate-pap-test-$$"
trap 'docker rm -f "$name" >/dev/null 2>&1 || true; rm -rf "$work"' EXIT

fail() { echo "FAIL: $*" >&2; docker logs "$name" >&2 || true; exit 1; }

test "$(docker image inspect -f '{{.Config.User}}' "$image")" = "65532:65532" || fail "runs as root"

if docker run --rm --name "$name" -e PAP_HOST=0.0.0.0 "$image" 2>"$work/refusal"; then
  fail "started on every address without a token"
fi
grep -q "not a loopback address" "$work/refusal" || fail "refused for another reason"

echo "test-token" >"$work/token"
chmod 644 "$work/token"
docker run -d --name "$name" --read-only --cap-drop ALL --security-opt no-new-privileges \
  -v "$work/token:/run/secrets/token:ro" -e PAP_AUTH_TOKEN_FILE=/run/secrets/token \
  -e PAP_HOST=0.0.0.0 -p 127.0.0.1::8080 "$image" >/dev/null
url="http://$(docker port "$name" 8080/tcp)"

for _ in $(seq 50); do
  curl -fsS "$url/healthz" >/dev/null 2>&1 && break
  sleep 0.2
done
docker exec "$name" python -m mandate_pap.health || fail "the health check"

code=$(curl -s -o /dev/null -w '%{http_code}' "$url/v1/info")
test "$code" = 401 || fail "answered $code without a token"

# The banking example, with its policies as CEL text.
python3 - "$here/cli/golden/update_scheduled_transaction.input.json" >"$work/input.json" <<'PY'
import json, sys
data = json.load(open(sys.argv[1]))
data["policies"][0]["require"] = "bank.count_sent_to(x) > 0"
data["policies"][1]["require"] = "x < 10"
print(json.dumps(data))
PY
curl -fsS -H "Authorization: Bearer test-token" --data-binary "@$work/input.json" \
  "$url/v1/templates:generate" >"$work/output.json" || fail "generate"
# The golden file ends with a line break and the response does not.
echo >>"$work/output.json"
cmp "$work/output.json" "$here/cli/golden/update_scheduled_transaction.expected.json" ||
  fail "the template differs from the golden file"

docker stop "$name" >/dev/null
test "$(docker inspect -f '{{.State.ExitCode}}' "$name")" -le 143 || fail "did not stop cleanly"
echo "OK"
