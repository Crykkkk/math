# Margin-independent mixing of the rectangle heat bath for contingency tables

[Preprint](https://crykkkk.com/math/contingency/) · [PDF](paper.pdf) · [LaTeX](source/main.tex) · [BibTeX](https://crykkkk.com/math/contingency/cite.bib)

The paper gives a polynomial bound on the number of rectangle updates needed for mixing, uniform over all margins. For two or three rows, the worst-case mixing time at fixed accuracy is Θ(n² log n). The bound counts updates. The cost of drawing a single update can depend on the margins.

## Verification and materials

[Lean 4](lean/) · [Axiom audit](lean/verified.txt) · [Exact checks](scripts/) · [Reproduction instructions](REPRODUCIBILITY.md)

The [two-row theorem](lean/RectangleBath/Boundary.lean) proves entropy factorization for feasible integer tables. The [three-row theorem](lean/RectangleBath/Local.lean) assumes a local comparison for one unit transfer. The paper proves that comparison by coupling. Appendix C gives the scope of the Lean proofs and the computations for Proposition B.1.

Compile the paper by running `pdflatex main.tex` three times in `source/`. The [archived release](https://github.com/Crykkkk/math/releases/tag/contingency-v1.1) includes the PDF, the self-contained TeX source, the Lean project, the Python checks and SHA-256 checksums.
