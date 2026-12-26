# raven-mandate-pap

[![CI](https://github.com/cgrodrigues/raven-mandate-pap/actions/workflows/ci.yml/badge.svg)](https://github.com/cgrodrigues/raven-mandate-pap/actions/workflows/ci.yml)
[![Licence: Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue.svg)](LICENSE)

A small, stateless component for the administration side (PAP) of an agent
authorisation system. It will do two things:

1. **Generate** the mandate template for a tool from the company policies, written
   in CEL, and the tool's annotated signature.
2. **Conform**: decide whether an issued mandate is a faithful instance of a template.

Both are written in Lean 4 and compiled to one executable. A thin HTTP wrapper
will let [Raven OS](https://github.com/cgrodrigues/raven-os), or any other
tool-calling agent platform, run it as a sidecar.

> **Status: early development.** `generate` works from the command line, and is proved
> never to give a template more permissive than the policies. `conform` and the HTTP
> wrapper are not implemented yet, so the guarantee does not reach mandates yet.

## What it aims to guarantee

Any call approved under a mandate that conforms to a generated template satisfies
every applicable policy in force. See [the guarantee](docs/guarantee.md) for the
theorems and which are proved, and [the threat model](docs/threat-model.md) for what they assume
and what they leave out.

## Build

You need [elan](https://github.com/leanprover/elan).

```bash
cd formal
lake build
./.lake/build/bin/mandate-pap info
```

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
`bank.count_sent_to(recipient) > 0`. To run it, from the root of the repository:

```bash
formal/.lake/build/bin/mandate-pap generate \
  < tests/cli/golden/update_scheduled_transaction.input.json
```

The executable reads expressions as syntax trees, not as CEL text.
[The fragment](docs/fragment.md) describes the input, the output and the error codes.

[CONTRIBUTING.md](CONTRIBUTING.md) covers the full set of checks.

## Citing

See [CITATION.cff](CITATION.cff).

## Licence

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
