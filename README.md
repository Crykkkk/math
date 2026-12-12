# Mathematics · Ruiyang Chen

[Research archive](https://crykkkk.com/math/) · Research drafts in mathematics and theoretical computer science. [ORCID](https://orcid.org/0009-0005-2936-1832) · [Blog](https://crykkkk.com/)

<!-- papers -->
| Date | Preprint | Materials |
| --- | --- | --- |
| 2026-12-12 | [A sharp shadow-enumerator bound on the distance of qubit codes](https://crykkkk.com/math/qubit/) | [PDF](preprints/qubit/paper.pdf) · [TeX](preprints/qubit/source) · [Partial Lean proofs](lean) |
| 2026-12-12 | [The sharp asymptotic distance of Type II weight enumerators](https://crykkkk.com/math/type-ii/) | [PDF](preprints/type-ii/paper.pdf) · [TeX](preprints/type-ii/source) · [Partial Lean proofs](lean) |
| 2026-12-03 | [The Price of Budgets in Matroid Intersection](https://crykkkk.com/math/matroid-intersection/) | [PDF](preprints/matroid-intersection/paper.pdf) · [Hexagon 2612.00276v1](https://hexagonmath.org/2612.00276v1) |
| 2026-12-02 | [Pointwise optimality of the Angel–Spinka disagreement bound](https://crykkkk.com/math/angel-spinka/) | [PDF](preprints/angel-spinka/paper.pdf) · [Hexagon 2612.00238v1](https://hexagonmath.org/2612.00238v1) |
<!-- /papers -->

## Verification and provenance

These are preprints. The two coding theory drafts use OpenAI models for proof development, writing and separate checks under the contributor’s direction. Both papers contain AI disclosures. The [Lean coverage table](lean/README.md) identifies the deductions proved and the analytic hypotheses that remain. Both full asymptotic arguments require mathematical review. Sharpness in the real enumerator programs does not imply the existence of codes attaining the bounds.

Run `sh lean/check.sh` with elan installed to build the pinned Lean 4 project and repeat the [axiom audit](lean/audit.txt). To typeset either coding theory draft, run `pdflatex main.tex` three times in its source directory.

The two Hexagon PDFs are unmodified copies credited to Ruiyang Chen under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See their linked records for details of AI use and human verification. This license applies only to those two PDFs.

## Research pages

Each entry in [papers.json](papers.json) uses the PDF at `preprints/<slug>/paper.pdf`. Run `python3 build.py` with Python 3.9+ to regenerate this index and the site, commit the updated README with your entry, and preview `_site` using `python3 -m http.server --directory _site`. A push to main rebuilds and deploys the site with GitHub Pages. The repository itself is public, including files outside the website.
