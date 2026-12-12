# Margin-independent mixing of the rectangle heat bath for contingency tables

[Preprint](https://crykkkk.com/math/contingency/) · [PDF](paper.pdf) · [LaTeX](source/main.tex) · [BibTeX](https://crykkkk.com/math/contingency/cite.bib)

The paper gives a polynomial bound on the number of rectangle updates needed for mixing, uniform over all margins. For two or three rows, the worst-case mixing time at fixed accuracy is Θ(n² log n). The bound counts updates. The cost of drawing a single update can depend on the margins.

## Reproduction

Run the commands from this directory. The self-contained LaTeX source builds with `tectonic source/main.tex`.

### Lean 4

Run `sh lean/check.sh` with elan installed. The [project](lean/) pins Lean and mathlib. See the [module guide](lean/README.md) and [axiom audit](lean/verified.txt).

- [Two rows](lean/RectangleBath/Boundary.lean) covers entropy factorization for nonnegative functions on feasible integer tables.
- [Three rows](lean/RectangleBath/Local.lean) derives the entropy inequality assuming a local comparison for a single unit transfer. The coupling that establishes this comparison and the general mixing theorem remain outside the formalization.

### Computational checks

The first three scripts run regression tests using the Python standard library.

```sh
python3 review/check.py
python3 review/advanced.py --all
python3 review/three.py --all
```

The two independent calculations for Appendix B each cover 12,047 cases after the reduction in the paper. One tests the signs of characteristic polynomial coefficients. The other checks positive semidefiniteness by fraction-free elimination. The main mixing theorem is independent of these computations.

```sh
uv run --with python-flint==0.9.0 python review/local_gap.py
uv run --with python-flint==0.9.0 python review/cross_gap.py
```

Keep Python assertions enabled. Expected outputs are in [review](review/). The first four columns of both spectral tables give the second-largest column sum, case count, singular case count and maximum nullity.
