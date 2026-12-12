# Lean proofs for two manuscripts by Ruiyang Chen

This supplement accompanies *Undecidability of bag containment and linear information inequalities* and *Universal linear images of entropy and rank cones*. It contains the Lean sources, the dependency lock file, eight audit drivers, a checker and reference transcripts.

## Reproduction

Use Lean 4.26.0 through Elan, Python 3, Git and a POSIX shell. The mathlib revision in the Lake manifest is `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. Install Elan first and ensure that the `lake` command is on the path. From the extracted directory run

```sh
(cd lean && lake exe cache get)
sh support/reproduce.sh
```

The first command obtains the pinned third-party packages and their precompiled cache. The archive contains no compiled proof objects. The second command builds the local modules, elaborates all audit drivers and checks their output. It uses two Lean threads by default. An existing setting of `LEAN_NUM_THREADS` takes precedence. If the archive was unpacked without executable bits, run `chmod +x lean/run` first.

Each audit driver lists its public declarations with `#print axioms`. The checker matches the list in order, rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`, and compares the complete transcript with its reference copy. The drivers also expose selected definitions and theorem types. The scripts exit on any failed build or audit. A successful run ends with `All Lean checks passed.`

## Reading the code

All entries below have the prefix `Amplify.`. Each driver is a file under `lean/`. The two top-level libraries are `Amplify` and `Amplify.Universality`. The fixed-sign refinement is in `Amplify.UCSigns` and `Amplify.UCSignSyntax`.

| Driver | Selected declarations | Scope |
| --- | --- | --- |
| Audit.lean | `main`, `database` | Entropy validity, Boolean query containment under the two semantics, legal arities and effectivity |
| ExtensionAudit.lean | `simultaneous` | Universal machine, entropy and field-specific rank validity, query structure, eightfold witness and graph comparison |
| HorizonAudit.lean | `Fixed.fixed_complete` | Fixed entropy forms, one schema and a shared reduction for the two semantics |
| SignAudit.lean | `Fixed.Signs.fixed_signs`, `Fixed.Signs.promised_hardness` | Fixed positive and negative supports after collecting nonempty entropy terms |
| LocalAudit.lean | `U.lemma2` | Local comparisons, joint routing of labelled slots, exact finite binary and arbitrary-field models |
| VectorAudit.lean | `U.lemma3` | Evaluation for an enumerable language, uniform distance estimate and witnesses |
| ImageAudit.lean | `U.theorem1`, `U.theorem4` | Closed and exact images, including the entropy and rank necessity arguments |
| SectionAudit.lean | `U.theorem7`, `U.Stream.effective_iff` | Compact section, supporting equations and enumeration of disjoint closed dyadic cubes |

### The database paper

Observations are partitions of a finite sample space. The input syntax uses ordinary relational atom occurrences with ordered lists of variables. The same query pair is evaluated under both semantics. The three-column construction provides the factor-of-eight example. The fixed-schema construction uses a separate strict violation. A binary linear observation may take values in a vector space of unrestricted dimension over the two-element field.

The graph library includes a program-indexed comparison and a transfer theorem with hypotheses on the query components. It uses a different graph to enforce types. The particular fixed four-graph construction, geometric restrictions and nonsemialgebraicity argument are proved in the paper. The coding library treats strict savings and includes a balanced-form construction with extra structure on the witnesses. The scalar-code promise and the improvement over the optimum of every finite-field linear code rely on the appendix.

### The universality paper

The local template has a finite list of integer linear tests. The instruction table may use several controls in one stationary instruction. In a zero-cost finite model the empty-stack readouts count three copies of the selected roots. The formal entropy definition uses natural logarithms, which gives a factor of `Real.log 2` on binary witnesses. This scale has no effect on the cones.

The exact-image statement fixes the number of variables before the enumerable set and realizes all listed directions by finite models. The common matrix has one column per nonempty subset. The closed-image theorem includes a converse over each fixed field. For the compact theorem, the formal effective description enumerates closed dyadic cubes disjoint from the target. The paper explains the equivalent language of open complements. The construction uses normalized limits of finite models.

The formal image statements quantify existentially over the dimension and the final matrix. The paper explains which additional data allow an effective choice. The descriptive complexity, logical, and sharp-factor applications are mathematical arguments in the manuscript. An axiom audit checks proof dependencies. Assessing correspondence to a mathematical question also requires inspection of the definitions and theorem statements.

## AI assistance

Under the author's direction, OpenAI models in Codex developed the arguments, wrote and reviewed the Lean proofs, and ran the checks.
