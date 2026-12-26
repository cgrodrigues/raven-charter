# Contributing

## Build and test

You need [elan](https://github.com/leanprover/elan), which installs the Lean
version pinned in `formal/lean-toolchain`, and [uv](https://docs.astral.sh/uv/).

```bash
cd formal
lake build --wfail            # warnings, including sorry, are errors
lake env lean Audit.lean      # checks the axioms behind every declaration
cd ..

uv sync
uv run ruff check
uv run ruff format --check
uv run mypy
uv run pytest                 # tests/cli needs the Lean build above
```

The files in `tests/cli/golden/` hold the exact expected output. If one changes,
the change to the generator is a breaking one.

## Rules

- **No `sorry` and no `admit` on `main`.** If a proof is stuck, say so in the
  pull request and propose a weaker statement.
- No axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
- The executable uses the same definitions as the theorems. Do not add a second
  implementation.
- Keep the Python wrapper thin. Logic belongs in Lean.
- Open an issue before adding a dependency, Mathlib included.
- Pin GitHub Actions to a full commit SHA, with the version in a comment.
- Write documentation in UK English.

## Commits

Use [Conventional Commits](https://www.conventionalcommits.org/), for example
`feat(lean): decode list types`. Mark a change to generated output with `!`.
