<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/raven-charter-wordmark-dark.svg">
    <img alt="Raven Charter" src="docs/assets/raven-charter-wordmark-light.svg" height="56">
  </picture>
</h1>

[![CI](https://github.com/cgrodrigues/raven-charter/actions/workflows/ci.yml/badge.svg)](https://github.com/cgrodrigues/raven-charter/actions/workflows/ci.yml)
[![Licence: Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue.svg)](LICENSE)

Raven Charter is a small, stateless component for the administration side (PAP) of an
agent authorisation system. Its command is `mandate-pap`. It does two things:

1. **Generate** the mandate template for a tool from the company policies, written
   in CEL, and the tool's annotated signature.
2. **Conform**: decide whether an issued mandate is a faithful instance of a template.

Both are written in Lean 4 and compiled to one executable. A thin HTTP service
in Python lets [Raven OS](https://github.com/cgrodrigues/raven-os), or any other
tool-calling agent platform, run it as a sidecar.

> **Status: early development.** Until 1.0, a minor version may change the output and the API.

## The guarantee

When a tool is registered, its mandate template is generated from the company policies
and the semantic types of the tool parameters. A theorem, proved once in Lean, guarantees
that any call approved under a mandate that conforms to that template satisfies every
applicable policy in force.

[The guarantee](docs/guarantee.md) states the theorems, and
[the threat model](docs/threat-model.md) says what they assume and what they leave out.
Above all, they assume that the parameter labels are right and that the host's gate follows
[these rules](docs/conform.md#what-the-gate-must-do).

## Example

An assistant may edit a scheduled payment, such as the rent. The company's policy
is that money only goes to someone it has paid before:

```yaml
- id: known-destination
  applies_to: payment_destination
  var: x
  require: bank.count_sent_to(x) > 0
```

The tool `update_scheduled_transaction` labels its `recipient` parameter
`payment_destination`, so the generated template carries the condition
`bank.count_sent_to(recipient) > 0`.

## Quick start with Docker

Version 0.1.0 was released under the project's earlier name, `raven-mandate-pap`, so its
image keeps that name. Later images will be `ghcr.io/cgrodrigues/raven-charter`.

```bash
export PAP_AUTH_TOKEN="$(openssl rand -hex 32)"
docker run -d --name mandate-pap --read-only --cap-drop ALL -p 127.0.0.1:8080:8080 \
  -e PAP_HOST=0.0.0.0 -e PAP_AUTH_TOKEN ghcr.io/cgrodrigues/raven-mandate-pap:0.1.0

curl -H "Authorization: Bearer $PAP_AUTH_TOKEN" \
  http://127.0.0.1:8080/v1/templates:generate --data-binary @- <<'JSON'
{
  "policies": [
    {"id": "known-destination", "applies_to": "payment_destination", "var": "x",
     "require": "bank.count_sent_to(x) > 0"}
  ],
  "signature": {
    "tool": "update_scheduled_transaction",
    "params": [
      {"name": "id", "type": "int", "label": "identifier"},
      {"name": "recipient", "type": "string", "label": "payment_destination"}
    ]
  },
  "maximums": {"max_uses": 50, "max_validity_seconds": 7200, "max_items": 20}
}
JSON
```

| Endpoint | Purpose |
|---|---|
| `POST /v1/templates:generate` | A template, from policies, a signature and maximums |
| `POST /v1/mandates:conform` | Whether a mandate conforms to a template |
| `GET /v1/info` | Versions and build |
| `GET /healthz` | Health check, without authentication |

[The API](docs/api.md) covers authentication, limits, errors and how to deploy it.

## Command line

Each release has the executable for Linux on x86-64. To build it, you need
[elan](https://github.com/leanprover/elan):

```bash
cd formal && lake build && cd ..
formal/.lake/build/bin/mandate-pap generate \
  < tests/cli/golden/update_scheduled_transaction.input.json
```

The executable reads expressions as syntax trees. Only the HTTP service reads CEL text.
[The fragment](docs/fragment.md) describes the input, the output and the error codes of
`generate`, and [mandates](docs/conform.md) those of `conform`.

[CONTRIBUTING.md](CONTRIBUTING.md) covers the full set of checks.

## Verify a release

Images are signed by the release workflow, without a long-lived key. Verify the signature,
then deploy by digest and not by tag. The signatures of 0.1.0 carry the earlier name of the
repository, so these commands use it; for later versions, use `raven-charter` throughout:

```bash
cosign verify ghcr.io/cgrodrigues/raven-mandate-pap:0.1.0 \
  --certificate-oidc-issuer https://token.actions.githubusercontent.com \
  --certificate-identity https://github.com/cgrodrigues/raven-mandate-pap/.github/workflows/release.yml@refs/tags/v0.1.0
```

`gh attestation verify` checks the provenance of the image and of the downloaded archive:

```bash
gh attestation verify oci://ghcr.io/cgrodrigues/raven-mandate-pap:0.1.0 --repo cgrodrigues/raven-mandate-pap
```

## Citing

See [CITATION.cff](CITATION.cff).

## Licence

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
