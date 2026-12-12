#!/bin/sh
set -eu
cd "$(dirname "$0")"
if ! command -v lake >/dev/null 2>&1; then
  echo 'Install Lean via elan, then rerun this file. The lean-toolchain file pins the release.' >&2
  exit 1
fi
lean --version
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean ]; then
  lake exe cache get
fi
lake build
lake env lean Audit.lean
