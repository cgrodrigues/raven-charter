# Changelog

Format: [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions follow
[Semantic Versioning](https://semver.org/). A change to the generated output for
the same input is a breaking change.

## [Unreleased]

## [0.3.0] - 2027-01-02

### Changed

- **Breaking:** `conform` checks the types of the extra bindings and conditions of a mandate.
  It takes them from two new fields of the input, `signature` and `connectors`, and refuses
  an extra expression whose types it does not know. A mandate without extra expressions needs
  neither field. The conditions of a template do not change, and nor do the gate model and
  the theorems. The check is tested, not proved: see `docs/threat-model.md`.
- **Breaking:** generated templates record generator version 0.3.0, so their `template_hash`
  differs from that of 0.2.0 and mandates must be issued again. The fragment version is
  still `1`, and the conditions, ranges and effects are the same.
- A gate must also refuse a call when an extra expression of its mandate is mistyped: see
  `docs/conform.md`.

### Added

- Violations `extra_type_mismatch`, `connector_used_as_value`, `extra_name_unknown`,
  `extra_type_unknown` and `signature_mismatch`.

### Fixed

- A mandate could have a mistyped extra condition, such as `false != 2`, or use the name of a
  connector as a value. The gate model always refuses those, but a gate that evaluates CEL may
  give them a value and approve. The generated conditions were never affected.

## [0.2.0] - 2026-12-29

### Changed

- **Breaking:** the fragment version is now `1`. A condition may have `context`, which a
  gate must check before it evaluates the expression. A gate written for fragment `0` would
  ignore it, so it must refuse these templates until it is updated: see `docs/conform.md`.
- **Breaking:** generated templates record generator version 0.2.0 and fragment version
  `1`, so their `template_hash` differs from that of 0.1.1 and mandates must be issued
  again. For policies without `with`, the conditions, ranges and effects are the same.
- A template with fragment version `0` is refused by `conform` with `unsupported_fragment`.

### Added

- Policies with context. With `with`, a policy reads other arguments of the same call, such
  as the complaint that an amount belongs to. The generator gives one condition for each
  combination of parameters with the right labels, and each condition lists the other
  parameters it reads in `context`. Optional parameters and lists are supported.
- Errors `incomplete_policy`, `duplicate_variable` and `duplicate_label`.
- The gate model refuses a condition with `context` when the call lacks one of its
  arguments. A host's gate must do the same: see `docs/conform.md`.
- A definition of what it means for a policy with context to hold, and theorems that relate
  the generated conditions to it: `relational_generator_covers`,
  `relational_generator_sound`, `relational_generator_complete` and
  `relational_policies_enforced`. The definition has not been reviewed outside the project.

## [0.1.1] - 2026-12-27

### Changed

- The project is now called Raven Charter. The repository, the Python package and, from
  this release, the container image are named `raven-charter` instead of
  `raven-mandate-pap`. The `mandate-pap` command, the `mandate_pap` module, the `PAP_*`
  settings and the HTTP API keep their names.
- The container image uses Python 3.15.
- Generated templates record generator version 0.1.1, so their `template_hash` differs from
  that of 0.1.0. Conditions, ranges and effects are the same.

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

[Unreleased]: https://github.com/cgrodrigues/raven-charter/compare/v0.3.0...HEAD
[0.3.0]: https://github.com/cgrodrigues/raven-charter/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/cgrodrigues/raven-charter/compare/v0.1.1...v0.2.0
[0.1.1]: https://github.com/cgrodrigues/raven-charter/compare/v0.1.0...v0.1.1
[0.1.0]: https://github.com/cgrodrigues/raven-charter/releases/tag/v0.1.0
