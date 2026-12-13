# Mathematics and theoretical computer science

[Preprints and BibTeX](https://crykkkk.com/math/) · [Google Scholar](https://scholar.google.com/citations?user=n-vWvDIAAAAJ) · [Lean 4 formalizations](#formalization-and-reproducibility) · [Archived versions](https://github.com/Crykkkk/math/releases)

<!-- papers -->
| Date | Preprint | Materials |
| --- | --- | --- |
| 2026-12-14 | [Margin-independent mixing of the rectangle heat bath for contingency tables](https://crykkkk.com/math/contingency/) | [PDF](preprints/contingency/paper.pdf) · [v1.1](https://github.com/Crykkkk/math/releases/tag/contingency-v1.1) · [TeX](preprints/contingency/source) · [Partial Lean proofs](preprints/contingency/lean) · [Checks](preprints/contingency/scripts) |
| 2026-12-13 | [Undecidability of bag query containment and unconditional linear information inequalities](https://crykkkk.com/math/bag-containment/) | [PDF](preprints/bag-containment/paper.pdf) · [v1.4](https://github.com/Crykkkk/math/releases/tag/bag-containment-v1.4) · [TeX](preprints/bag-containment/source) · [Partial Lean proofs](supplements/entropy) |
| 2026-12-13 | [Universal linear images of entropy and rank cones](https://crykkkk.com/math/universal-images/) | [PDF](preprints/universal-images/paper.pdf) · [v1.4](https://github.com/Crykkkk/math/releases/tag/universal-images-v1.4) · [TeX](preprints/universal-images/source) · [Partial Lean proofs](supplements/entropy) |
| 2026-12-12 | [A sharp shadow-enumerator bound on the distance of qubit codes](https://crykkkk.com/math/qubit/) | [PDF](preprints/qubit/paper.pdf) · [TeX](preprints/qubit/source) · [Partial Lean proofs](lean) |
| 2026-12-12 | [The sharp asymptotic distance of Type II weight enumerators](https://crykkkk.com/math/type-ii/) | [PDF](preprints/type-ii/paper.pdf) · [TeX](preprints/type-ii/source) · [Partial Lean proofs](lean) |
| 2026-12-03 | [The Price of Budgets in Matroid Intersection](https://crykkkk.com/math/matroid-intersection/) | [PDF](preprints/matroid-intersection/paper.pdf) · [Hexagon 2612.00276v1](https://hexagonmath.org/2612.00276v1) |
| 2026-12-02 | [Pointwise optimality of the Angel–Spinka disagreement bound](https://crykkkk.com/math/angel-spinka/) | [PDF](preprints/angel-spinka/paper.pdf) · [Hexagon 2612.00238v1](https://hexagonmath.org/2612.00238v1) |
<!-- /papers -->

## Formalization and reproducibility

**Bag containment and universal images.** The two papers share a [Lean 4 supplement](supplements/entropy/). It covers the fixed-schema containment reduction, fixed entropy forms, closed and exact images, the compact section theorem and the exact two-value theorem. The [guide](supplements/entropy/README.md) maps the results to nine audit drivers and describes which arguments remain in the manuscripts. For either paper, run `pdflatex main.tex` three times in its `source` directory.

**Contingency tables.** The [Lean project](preprints/contingency/lean/) proves the two-row entropy inequality for integer tables. The three-row proof in Lean assumes a local comparison. The paper supplies the coupling and the general mixing proof. [Reproduction instructions](preprints/contingency/) cover the Lean audit, regression tests and two exact calculations for Appendix B.

**Coding theory.** The [Lean 4 project](lean/) formalizes selected arguments from the two coding theory papers. These include inequalities for Pauli weight enumerators and a spectral rigidity result for Type II enumerators under explicit cutoff hypotheses. The [module guide](lean/README.md) lists the hypotheses and conclusions of each formalized step. The full asymptotic proofs remain in the manuscripts.

- **Lean 4.** With elan installed, run `sh lean/check.sh` from the repository root to build the project and reproduce the [axiom audit](lean/audit.txt).
- **LaTeX.** Run `pdflatex main.tex` three times in either paper’s `source` directory to resolve cross-references.

## Provenance and attribution

The database, information theory, contingency table and coding theory preprints disclose the use of OpenAI models in proof development, drafting and verification. The Hexagon records document AI use and the scope of human review for the other two papers.

The PDFs of [The Price of Budgets in Matroid Intersection](https://hexagonmath.org/2612.00276v1) and [Pointwise optimality of the Angel–Spinka disagreement bound](https://hexagonmath.org/2612.00238v1) by Ruiyang Chen are reproduced unchanged under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This license applies only to those two PDFs.

<details>
<summary>Updating the index</summary>

Add the PDF at `preprints/<slug>/paper.pdf` and its metadata to [papers.json](papers.json). Run `python3 build.py` with Python 3.9 or later to regenerate the table and website. Preview the site with `python3 -m http.server --directory _site`. Commit the updated README with the paper and metadata. GitHub Actions deploys the site on pushes to `main`.

</details>
