import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite consequences of the three Cauchy evaluations in the qubit paper.
We deliberately expose the estimates for the analytic integrals as hypotheses.
All index sets are arbitrary finite sets and all masses are real.
-/
namespace ThreeHoles

variable {ι : Type*}

/-- At a positive radius, the high signed Q mass is controlled by its
lower coefficient bound and the uncrossed low terms. -/
theorem highQ (s : Finset ι) (q p : ι → ℝ) (e low : ℝ)
    (h : ∀ j ∈ s, 0 ≤ q j + p j) (hp : ∀ j ∈ s, 0 ≤ p j)
    (hl : 0 ≤ low) (hb : |low + ∑ j ∈ s, q j| ≤ e) :
    ∑ j ∈ s, |q j| ≤ 2 * (∑ j ∈ s, p j) + e := by
  have hq : ∑ j ∈ s, q j ≤ e := by linarith [(abs_le.mp hb).2]
  calc
    ∑ j ∈ s, |q j| ≤ ∑ j ∈ s, (q j + 2 * p j) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      -- p is nonnegative in the application
      apply abs_le.mpr
      constructor
      · linarith [h j hj]
      · linarith [hp j hj]
    _ ≤ 2 * (∑ j ∈ s, p j) + e := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith

/-- The crossed low terms of the neighbouring Q-chart in the shadow
evaluation can have either sign. The ordinary chart dominates them. -/
theorem highZ (s : Finset ι) (q signed : ι → ℝ)
    (ordinary shadow low err₁ err₂ : ℝ)
    (hdom : ∀ j ∈ s, signed j ≤ q j) (hl : 0 ≤ low)
    (hp : |ordinary - ∑ j ∈ s, q j| ≤ err₁)
    (hs : |low + shadow - ∑ j ∈ s, signed j| ≤ err₂) :
    shadow ≤ ordinary + err₁ + err₂ := by
  have hle := Finset.sum_le_sum hdom
  linarith [(abs_le.mp hp).1, (abs_le.mp hs).2]

/-- The one-sided control of the ordinary residue sum. For each term the
old contribution decreases, or a new contribution is bounded by its toll. -/
theorem entering_terms (s : Finset ι) (old new low : ι → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hl : ∀ j ∈ s, 0 ≤ low j) (ho : ∀ j ∈ s, 0 ≤ old j)
    (hstep : ∀ j ∈ s, new j ≤ old j ∨ new j ≤ e * low j) :
    ∑ j ∈ s, new j ≤ (∑ j ∈ s, old j) + e * ∑ j ∈ s, low j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro j hj
  rcases hstep j hj with hd | hnew
  · exact hd.trans (le_add_of_nonneg_right (mul_nonneg he (hl j hj)))
  · exact hnew.trans (le_add_of_nonneg_left (ho j hj))

/-- Absorb the high terms. Here D is the common Cauchy error scale,
A the maximum ordinary mass, J the weighted high mass. -/
theorem absorb {D A J C B e : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hcommon : D ≤ C * (A + J)) (hhigh : J ≤ B * A + e * D)
    (hsmall : C * e ≤ 1 / 2) :
    D ≤ 2 * C * (1 + B) * A := by
  linarith only [hcommon, mul_le_mul_of_nonneg_left hhigh hC,
    mul_le_mul_of_nonneg_right hsmall hD]

/-- No gap can persist if two good radii have the separation forced by
positivity and the common error is small. All constants are finite. -/
theorem no_gap (s : Finset ι) (old new low : ι → ℝ)
    {A D J C B e ε P₁ P₂ : ℝ} (hA : 0 < A) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hcommon : D ≤ C * (A + J)) (hhigh : J ≤ B * A + e * D)
    (hsmall : C * e ≤ 1 / 2) (hε : 0 ≤ ε)
    (hdecay : 24 * ε * C * (1 + B) < 1)
    (hl : ∀ j ∈ s, 0 ≤ low j) (ho : ∀ j ∈ s, 0 ≤ old j)
    (hmass : ∑ j ∈ s, low j ≤ D)
    (hstep : ∀ j ∈ s, new j ≤ old j ∨ new j ≤ ε * low j)
    (heval₁ : |P₁ - ∑ j ∈ s, old j| ≤ ε * D)
    (heval₂ : |P₂ - ∑ j ∈ s, new j| ≤ ε * D)
    (hgap : P₁ ≤ A / 4) (hpeak : A / 2 ≤ P₂) : False := by
  have hbound := absorb hD hC hcommon hhigh hsmall
  have hentry := entering_terms s old new low ε hε hl ho hstep
  have hdiff : P₂ ≤ P₁ + 3 * ε * D := by
    linarith only [hentry, (abs_le.mp heval₁).1, (abs_le.mp heval₂).2,
        mul_le_mul_of_nonneg_left hmass hε]
  linarith only [hgap, hpeak, hdiff, mul_le_mul_of_nonneg_left hbound hε,
        mul_lt_mul_of_pos_right hdecay hA]

#print axioms highQ
#print axioms highZ
#print axioms entering_terms
#print axioms absorb
#print axioms no_gap

end ThreeHoles

