import Amplify.CompilerTests

/-!
The signed lists are determined by the finite transition table. The compiler
uses finite equality tests and chooses an order for each finite enumeration,
which is why the Lean definitions are noncomputable for abstract finite types.
For a concrete table one may use its given row order. Empty sets are removed
so that the query reduction uses relations of positive arity.
-/
noncomputable section
namespace Amplify
open Classical
variable {Q A L ι : Type} [SemilatticeSup L] [OrderBot L] {H : L → ℝ}

namespace Compiler

def clean (l : List (Finset ι)) : List (Finset ι) :=
  l.filter (fun S => decide (0 < S.card))

theorem clean_nonempty (l : List (Finset ι)) (S : Finset ι) (h : S ∈ clean l) :
    S.Nonempty :=
  Finset.card_pos.mp (of_decide_eq_true (List.mem_filter.mp h).2)

theorem part_clean (sh : Shannon H) (v : ι → L) (l : List (Finset ι)) :
    part H v (clean l) = part H v l := by
  induction l with
  | nil => rfl
  | cons S l ih =>
    by_cases e : S = ∅
    · subst S
      simpa [clean, part, sh.empty] using ih
    · have h : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr e
      simpa [clean, part, h] using ih

end Compiler
open Compiler
variable [Fintype Q] [Fintype A]

def posTerms (M : Machine Q A) : List (Finset (Label Q A)) :=
  clean (repeatTerms 288 ((tests M).flatMap positive) ++ (initial M).flatMap negative)

def negTerms (M : Machine Q A) : List (Finset (Label Q A)) :=
  clean (repeatTerms 288 ((tests M).flatMap negative) ++ (initial M).flatMap positive)

theorem posTerms_nonempty (M : Machine Q A) (S : Finset (Label Q A)) (h : S ∈ posTerms M) :
    S.Nonempty := clean_nonempty _ S h

theorem negTerms_nonempty (M : Machine Q A) (S : Finset (Label Q A)) (h : S ∈ negTerms M) :
    S.Nonempty := clean_nonempty _ S h

theorem compile_eq (M : Machine Q A) (v : Template Q A L) (sh : Shannon H) :
    linval H v (posTerms M) (negTerms M) = 288 * total H v (tests M) - seed M v H := by
  unfold posTerms negTerms linval
  rw [part_clean sh, part_clean sh]
  simpa only [linval, initial_spec, Nat.cast_ofNat] using
    expand_sub H v (tests M) (initial M) 288

theorem compile_bound (M : Machine Q A) (v : Template Q A L) (sh : Shannon H) :
    ∃ δ : ℝ, 0 ≤ δ ∧ Good M v H δ ∧
      linval H v (posTerms M) (negTerms M) = 288 * δ - seed M v H :=
  ⟨total H v (tests M), total_nonneg sh v _, (tests_spec M).mp (covered_total sh v _),
    compile_eq M v sh⟩

theorem compile_zero (M : Machine Q A) (v : Template Q A L) (sh : Shannon H)
    (ok : Good M v H 0) : linval H v (posTerms M) (negTerms M) = -seed M v H := by
  rw [compile_eq M v sh, total_zero sh ((tests_spec M).mpr ok), mul_zero, zero_sub]

end Amplify
