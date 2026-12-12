#!/bin/sh
set -eu
cd "$(dirname "$0")"
if ! command -v lake >/dev/null 2>&1; then
    if [ -x "$HOME/.elan/bin/lake" ]; then
        PATH="$HOME/.elan/bin:$PATH"
        export PATH
    else
        echo 'Install elan with the toolchain named in lean-toolchain, then rerun.' >&2
        exit 1
    fi
fi
lean --version
dep=".lake/packages/mathlib/.lake/build/lib/lean/Mathlib"
if [ ! -f "$dep/Analysis/SpecialFunctions/Log/NegMulLog.olean" ] ||
   [ ! -f "$dep/Tactic/FinCases.olean" ]; then
    # Only the module closures used by the proof are needed.
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' RectangleBath/*.lean | sort -u)
fi
lake build
lake env lean Audit.lean
