# Changelog

Format: [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions follow
[Semantic Versioning](https://semver.org/). A change to the generated output for
the same input is a breaking change.

## [Unreleased]

## [0.1.0] - 2026-12-27

### Added

- HTTP service that takes policies and conditions as CEL text, with an optional bearer token.
- Container image, signed and with an SBOM and a provenance attestation.
- `mandate-pap conform`: whether a mandate is a faithful instance of a template.
- Reference model of the host's gate, and the proof of the guarantee
  (`policies_enforced`, from `conform_sound` and `generator_sound`).
- Proofs that a generated template is never more permissive than the policies
  (`generator_sound`), refuses nothing that they allow (`generator_complete`), and keeps
  its conditions when others are added (`add_preserves`).
- `mandate-pap generate`: from policies, a tool signature and the tenant's maximums
  to a mandate template in canonical JSON.
- The supported CEL fragment: syntax tree, type check, semantics and CEL text.
- `mandate-pap info`, which prints the generator and fragment versions.
- Proof audit that rejects `sorry` and any non-standard axiom.
- Continuous integration and security workflows.

[Unreleased]: https://github.com/cgrodrigues/raven-mandate-pap/compare/v0.1.0...HEAD
[0.1.0]: https://github.com/cgrodrigues/raven-mandate-pap/releases/tag/v0.1.0
