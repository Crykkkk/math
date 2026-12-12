# Lean companion to the qubit and Type II papers

The project uses Lean 4.26.0 and mathlib v4.26.0 at commit `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. Run `sh check.sh` in this directory. On a new machine with elan, the script fetches the pinned dependencies and binary caches. The build and audit can also be run manually.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The release contains no pre-built dependencies. The project was tested on macOS arm64. There are 68 individual axiom reports. Audit.lean inspects all 239 theorem declarations from eight local modules including private and compiler-generated entries, rejects local axioms and checks that the union of transitive axiom dependencies is contained in propext, Classical.choice and Quot.sound. The count is a build diagnostic. It does not count independent mathematical results.

| Module | Checked deduction | Analytic or mathematical inputs still required |
|---|---|---|
| PauliMatrices | QuantumLP.Pauli.quantum_code and quantum_signs. Concrete Pauli tensors, orthogonality and spanning, trace, rank, spin flip, coefficient positivity and characterization of vanishing in each weight for any Hermitian idempotent of rank K at least two | Identification of an abstract code subspace with its orthogonal projector |
| Quantum | Weight aggregation and dual transforms. Nonzero difference, signs and interpolation to smaller dimensions | Feasible starting pair for interpolation. Differentiation of the lower-bound witness is in the paper |
| Separation | TypeIVSeparation.nearest and strict_rains, angular estimates, comparison of opposite saddle factors | A probability measure on the indicated interval with the exact corner moment, obtained in the paper from the mixed boundary problem |
| Angle | Complex chain rule, angular sign on the adjacent curve, real endpoint derivative | Local representatives and their transformation and boundary identities |
| Charts | Differential pullback, exceptional pole, crossed-pole table, paired scalar factors, absolute normalization and a decreasing monomial after entry | Holomorphic lift, contours and application of the residue theorem |
| Residues | High-index estimates and finite absorption, entry toll and ThreeHoles.no_gap | Uniform saddle and Cauchy estimates, two good radii and inequalities with the displayed margins |
| Binary | Two moments imply strict improvement. The shifted cutoff test forces the upper coefficient. TypeII.spectral_rigidity_of_cutoffs proves equality of the limiting measure with the atomic law | Moment and support assumptions, cutoff convergence, modal test norms, Airy zeros and Wronskian identities |
| Transfer | A shifted test bounds the largest bin of a nonnegative finite array. Integrability and limiting moment identity follow by cutoff and tail estimates | Uniform analytic test identity, reference bounds and convergence, summable envelopes and a vaguely converging subsequence |

The real-variable, analytic and limiting arguments are recorded in the two manuscripts. Neither full asymptotic theorem is claimed as a Lean theorem. The separate numerical enclosure checks use Arb via python-flint.

