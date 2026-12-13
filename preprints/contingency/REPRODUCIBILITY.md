# Margin-independent mixing of the rectangle heat bath for contingency tables

Ruiyang Chen · 14 December 2026

## Reproducibility materials

Appendix C maps the proofs to the Lean declarations and Python calculations. The code corresponds to [the public snapshot](https://github.com/Crykkkk/math/tree/20694a2be2fe9ed44328d85e490151cd883850c9/preprints/contingency). This package uses the directory name `scripts/` in place of `review/`. Only the path in a docstring and the module guide have been adjusted. The Lean sources and executable Python logic are unchanged.

Run the commands from the unzipped directory. The TeX file for submission is distributed separately.

## Lean

Install Elan and Git. Keep the toolchain and Lake manifest unchanged. The first build needs network access for mathlib and its cache.

```sh
sh lean/check.sh
```

The project uses Lean 4.26.0 and mathlib commit 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67. The [audit](lean/Audit.lean) traverses 14 local proof modules. The [reference transcript](lean/verified.txt) contains 245 declarations including generated and private theorems. The only transitive axioms are propext, Classical.choice and Quot.sound.

- RectangleBath.two_rows proves the entropy inequality on feasible integer two-row tables.
- RectangleBath.Three.entropy assumes RectangleBath.Three.Local. The coupling used to obtain this hypothesis remains a manuscript argument.
- The general convergence theorem, entropy asymptotics and continuous limit are analytic results. The Lean project does not verify the integer matrix enumerations.

## Proposition B.1

With Python and uv installed, leave assertions enabled and run both commands.

```sh
uv run --with python-flint==0.9.0 python scripts/local_gap.py
uv run --with python-flint==0.9.0 python scripts/cross_gap.py
```

Compare the output with [the polynomial test](scripts/local-gap-output.txt) and [the elimination test](scripts/cross-gap-output.txt). Each program covers 12,047 cases and reports 605 singular matrices, with maximum nullity two. The first program also hashes the polynomial data. This finite test applies when at most one column sum exceeds ten.

## Regression tests

These smaller tests use the Python standard library. Their output files are in the same directory as the scripts.

```sh
python3 scripts/check.py
python3 scripts/advanced.py --all
python3 scripts/three.py --all
```
