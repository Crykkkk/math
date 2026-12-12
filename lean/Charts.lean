import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Möbius chart calculations for the three Cauchy evaluations.
The differential has a rational extension at y = -1/3.
Its coefficient below is also defined when the evaluation pole goes to infinity.
-/
noncomputable section
namespace ThreeCharts

def T {𝕜 : Type*} [Field 𝕜] (x : 𝕜) := (1-x)/(1+3*x)
def h {𝕜 : Type*} [Field 𝕜] (x : 𝕜) := (1+3*x)/2

theorem pullback (y u : ℂ) (h₁ : 1 + 3*y ≠ 0) (h₂ : y - 1 ≠ 0)
    (h₃ : (1+3*u)*y - (1-u) ≠ 0) :
    (1/(T y - u) - 1/T y)*(-4/(1+3*y)^2)
      = (1+3*u)/((1+3*u)*y-(1-u))-1/(y-1) := by
  have hy : 1 - y ≠ 0 := fun a => h₂ (by linear_combination -a)
  have hi : T y - u = -((1+3*u)*y-(1-u))/(1+3*y) := by
    unfold T
    apply (eq_div_iff h₁).2
    rw [sub_mul, div_mul_cancel₀ _ h₁]
    ring
  rw [hi]
  unfold T
  field_simp
  ring

theorem ordinary_pole (y u : ℂ) (hu : 1 + 3*u ≠ 0) :
    (1+3*u)/((1+3*u)*y-(1-u)) = 1/(y - T u) := by
  have eq : (1+3*u)*y-(1-u) = (1+3*u)*(y - T u) := by
    unfold T
    rw [mul_sub, mul_div_cancel₀ _ hu]
  rw [eq, ← div_div, div_self hu]

theorem infinite_pole (y u : ℂ) (hu : 1 + 3*u = 0) :
    (1+3*u)/((1+3*u)*y-(1-u)) = 0 := by rw [hu, zero_div]

theorem involution (r : ℝ) (hr : 1+3*r ≠ 0) : T (T r) = r := by
  have h₁ : 1 + 3*T r = 4/(1+3*r) := by
    unfold T
    field_simp
    ring
  have h₂ : 1 - T r = (4*r)/(1+3*r) := by
    apply (eq_div_iff hr).2
    unfold T
    rw [sub_mul, div_mul_cancel₀ _ hr]
    ring
  rw [T, h₁, h₂, div_div_div_cancel_right₀ hr]
  ring

/-- The four nontrivial entries of the pole table together with all inequalities
needed to decide which poles may be crossed. -/
theorem pole_table (r : ℝ) (hr : 0 < r) (hc : r < 1/3) :
    T (T r) = r ∧ T (-T r) = -T (-r) ∧ T (-T (-r)) = -T r ∧
    T (T (-r)) = -r ∧ 1 < T (-r) ∧ 1/3 < T r ∧ T r < 1 := by
  have hp : 0 < 1 + 3*r := by linarith
  have hm : 0 < 1 + 3*(-r) := by linarith
  have cross (x : ℝ) (a : 1+3*x ≠ 0) (b : 1+3*(-x) ≠ 0) :
      T (-T x) = -T (-x) := by
    have h₁ : 1 - (-T x) = 2*(1-(-x))/(1+3*x) := by
      apply (eq_div_iff a).2
      rw [sub_neg_eq_add, add_mul, T, div_mul_cancel₀ _ a]
      ring
    have h₂ : 1 + 3*(-T x) = -2*(1+3*(-x))/(1+3*x) := by
      apply (eq_div_iff a).2
      rw [add_mul, mul_assoc, neg_mul, T, div_mul_cancel₀ _ a]
      ring
    rw [T, h₁, h₂, div_div_div_cancel_right₀ a, T]
    rw [← neg_div, div_eq_div_iff (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) b) b]
    ring
  refine ⟨involution r hp.ne', cross r hp.ne' hm.ne', ?_, involution (-r) hm.ne',
    ?_, ?_, ?_⟩
  · simpa only [neg_neg] using cross (-r) hm.ne' (by simpa using hp.ne')
  · exact (lt_div_iff₀ hm).mpr (by linarith)
  · exact (lt_div_iff₀ hp).mpr (by linarith)
  · exact (div_lt_iff₀ hp).mpr (by linarith)

/-- The odd sign in the third row is carried by the padding power. -/
theorem paired_factors {r : ℝ} (hr : 0 < r) {n l : ℕ}
    (parity : (-1 : ℝ)^l = (-1 : ℝ)^n) :
    (h r)^(n+l) * (1 + T r)^l = (h r)^n * (1+r)^l ∧
    (h r)^(n+l) * (1 - T r)^l = (-h r)^n * (-2*r)^l := by
  have hp : 0 < 1 + 3*r := by linarith
  have hpos : h r * (1 + T r) = 1+r := by
    unfold h T
    field_simp
    ring
  have hneg : h r * (1 - T r) = -1 * (-2*r) := by
    unfold h T
    field_simp
    ring
  constructor
  · rw [pow_add, mul_assoc, ← mul_pow, hpos]
  · rw [pow_add, mul_assoc, ← mul_pow, hneg, mul_pow, parity, ← mul_assoc,
        mul_comm ((h r)^n), ← mul_pow, neg_one_mul]

/-- The Q terms crossed in the shadow chart have exactly the ordinary
absolute normalization, including the monomial factor. -/
theorem paired_absolute {r q : ℝ} (hr : 0 < r) (hc : r < 1/3) (hq : 0 ≤ q)
    (j n : ℕ) : |(-h r)^n * q * (-T r)^j| = (h r)^n * q * (T r)^j := by
  have hp : 0 < h r := by unfold h; positivity
  have ht : 0 < T r := div_pos (by linarith) (by linarith)
  simp only [abs_mul, abs_pow, abs_neg, abs_of_pos hp, abs_of_pos ht, abs_of_nonneg hq]

/-- Entry in the ordinary sum is one-sided. An index can enter only once,
and after entry its monomial decreases. -/
theorem entry {r t s q : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t < 1/3)
    (hq : 0 ≤ q) (j : ℕ) :
    (if T t < s then q * (T t)^j else 0) ≤
      (if T r < s then q * (T r)^j else 0) ∨
     (T t < s ∧ s ≤ T r ∧ q * (T t)^j ≤ q * s^j) := by
  have hp : 0 < T t := div_pos (by linarith) (by linarith)
  have hd : T t ≤ T r := by
    unfold T
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  by_cases h₀ : T r < s
  · left
    rw [if_pos h₀, if_pos (hd.trans_lt h₀)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hd _) hq
  by_cases h₁ : T t < s
  · exact Or.inr ⟨h₁, not_lt.mp h₀, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le h₁.le _) hq⟩
  · left
    rw [if_neg h₁, if_neg h₀]

#print axioms pullback
#print axioms ordinary_pole
#print axioms infinite_pole
#print axioms pole_table
#print axioms paired_factors
#print axioms paired_absolute
#print axioms entry

end ThreeCharts

