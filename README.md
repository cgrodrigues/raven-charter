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

> **Status: early development.** The repository holds the project skeleton only.
> `generate`, `conform`, the proofs and the HTTP wrapper are not implemented yet.

## What it aims to guarantee

Any call approved under a mandate that conforms to a generated template satisfies
every applicable policy in force. See [the guarantee](docs/guarantee.md) for the
planned theorems and [the threat model](docs/threat-model.md) for what they assume
and what they leave out.

## Build

You need [elan](https://github.com/leanprover/elan).

```bash
cd formal
lake build
./.lake/build/bin/mandate-pap info
```

[CONTRIBUTING.md](CONTRIBUTING.md) covers the full set of checks.

## Citing

See [CITATION.cff](CITATION.cff).

## Licence

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
