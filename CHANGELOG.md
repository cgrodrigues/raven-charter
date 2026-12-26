# Changelog

Format: [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions follow
[Semantic Versioning](https://semver.org/). A change to the generated output for
the same input is a breaking change.

## [Unreleased]

### Added

- `mandate-pap conform`: whether a mandate is a faithful instance of a template.
- Reference model of the host's gate, and the proof of the guarantee
  (`policies_enforced`, from `conform_sound` and `generator_sound`).
- Proofs that a generated template is never more permissive than the policies
  (`generator_sound`), refuses nothing that they allow (`generator_complete`), and keeps
  its conditions when others are added (`add_preserves`).
- `mandate-pap generate`: from policies, a tool signature and the tenant's maximums
  to a mandate template in canonical JSON.
- The supported CEL fragment: syntax tree, type check, semantics and CEL text.
- Lean project with an `info` command that prints the generator and fragment versions.
- Proof audit that rejects `sorry` and any non-standard axiom.
- Empty Python package for the HTTP wrapper.
- Continuous integration and security workflows.
