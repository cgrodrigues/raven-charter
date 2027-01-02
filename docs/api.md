# The HTTP API

The service runs the Lean executable once per request. It checks the token and the limits,
turns CEL text into syntax trees, and passes the rest through. It keeps no state.

## Endpoints

| Endpoint | Body | Answer |
|---|---|---|
| `POST /v1/templates:generate` | [`policies`, `signature`, `maximums`](fragment.md#input) | The template, exactly as the executable prints it |
| `POST /v1/mandates:conform` | [`mandate`, `template`, and optionally `signature` and `connectors`](conform.md) | The verdict. Always status 200, so read `verdict` |
| `GET /v1/info` | | Versions and build |
| `GET /healthz` | | `{"status": "ok"}`, without authentication |

Bodies are JSON in UTF-8. They differ from the executable's input in one way: these fields
hold CEL text, and not syntax trees.

- `policies[].require`
- `mandate.extra_conditions[]`
- `mandate.extra_bindings[].expr`

`signature` and `connectors` give `mandates:conform` the types of what a mandate adds, and are
the same as for the executable. A mandate with extra expressions needs them:

```json
{
  "mandate": {"extra_conditions": ["bank.count_sent_to(recipient) >= 3"], "...": "..."},
  "template": {"...": "..."},
  "signature": {"tool": "...", "params": ["..."]},
  "connectors": {"bank": {"count_sent_to": {"params": ["string"], "returns": "int"}}}
}
```

Without them, or with a mistyped expression, the status is 200 and the verdict is
`non_conformant`, with [these violations](conform.md#verdict): `extra_type_mismatch`,
`connector_used_as_value`, `extra_name_unknown`, `extra_type_unknown` or `signature_mismatch`.
Status 400 is for a `signature` or `connectors` that cannot be read.

An expression has at most 8192 characters. The service refuses a string literal with a line
break inside it, or with the escapes `\?`, `` \` `` or `\X`, because `cel-python` misreads them.

## Errors

The shape is the executable's: `{"error": {"code": "...", "message": "...", "path": "..."}}`.

| Status | Code | Meaning |
|---|---|---|
| 400 | [Those of the executable](fragment.md#errors) | The executable refused the input |
| 400 | `invalid_cel` | A CEL syntax error |
| 400 | `expression_too_long` | Over 8192 characters |
| 401 | `unauthorised` | The token is missing or wrong |
| 404, 405 | `not_found`, `method_not_allowed` | |
| 413 | `body_too_large` | Over 256 KiB |
| 500 | `internal_error` | The service or the executable failed |
| 504 | `timeout` | Over 5 seconds |

Above 64 connections at once, the service answers 503 in plain text. Treat every status other
than 200 as a refusal.

An object with the same key twice is `invalid_json`. A number with a fraction or an exponent
is `invalid_input`.

## Settings

| Variable | Default | Content |
|---|---|---|
| `PAP_HOST` | `127.0.0.1` | Address to listen on |
| `PAP_PORT` | `8080` | Port |
| `PAP_AUTH_TOKEN_FILE` | | File with the bearer token. Preferred, and wins over the next one |
| `PAP_AUTH_TOKEN` | | The bearer token |
| `PAP_EXECUTABLE` | `mandate-pap` | The Lean executable |

## Deployment

- **As a sidecar:** the client shares the network namespace, as in a Kubernetes pod. Keep the
  default address, and no token is needed. The image's health check runs inside the container.
  A Kubernetes `httpGet` probe cannot reach a loopback address: use an `exec` probe with
  `python -m mandate_pap.health`.
- **Anywhere else:** set `PAP_HOST` and a token. Without a token, the service refuses to
  listen on an address that is not loopback.
- **TLS:** the service has none. Put a service mesh or a reverse proxy in front of it, also to
  limit slow and idle connections.
- **Container:** it runs as user 65532 and needs no capabilities and no writable file system.
  Set a memory limit.

The log has a line per request with its id, endpoint, status, outcome and duration, and no
content of the request. The id is also in the `X-Request-Id` header.

## Which generator is this?

- `build.executable_sha256` in `/v1/info` is the SHA-256 of the executable, which is also in
  the release's `SHA256SUMS`. `build.revision` is the commit that the image was built from.
  The service reports both about itself, so they identify an honest service and do not expose
  a false one.
- To trust an image, verify its signature and deploy it by digest. The
  [README](../README.md#verify-a-release) shows how.
- To confirm that a template came from the generator, generate it again and compare
  `template_hash`. The same input always gives the same bytes.
