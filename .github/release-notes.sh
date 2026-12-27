#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Check that VERSION is the version everywhere, and print its section of the changelog.
set -euo pipefail
cd "$(dirname "$0")/.."
version=$1

has() { grep -qxF -- "$2" "$1" || { echo "$1 does not say: $2" >&2; exit 1; }; }
has pyproject.toml "version = \"$version\""
has formal/MandatePap/Version.lean "def generatorVersion : String := \"$version\""
has CITATION.cff "version: \"$version\""

notes=$(awk -v start="## [$version]" '
  index($0, "## [") == 1 { inside = index($0, start) == 1; next }
  /^\[[^]]*\]: / { next }
  inside' CHANGELOG.md)
test -n "${notes//[[:space:]]/}" || { echo "CHANGELOG.md has nothing on $version" >&2; exit 1; }
echo "$notes"
