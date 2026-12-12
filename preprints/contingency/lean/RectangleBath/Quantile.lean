import RectangleBath.Channel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Real inequalities for the displacement of a nested quantile coupling.
All masses may be unnormalized. The geometric ratio bound for the distance
tails and the combinatorial comparison of conditional weights are inputs.
-/
noncomputable section
namespace RectangleBath
open Finset Real

/-- A log-concave distance law with mass t at distance zero satisfies
T(j+1) ≤ (1-t)T(j). The sum of the tails controls the mean drop. -/
theorem tail_control (a : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (T : ℕ → ℝ) (init : T 0 = 1)
    (recurrence : ∀ j < a, T (j+1) ≤ (1-t)*T j) :
    t * (∑ j ∈ range a, T (j+1)) ≤ (1-t) * (1-(1-t)^a) := by
  have hr := sub_nonneg.mpr hu
  have hp (j : ℕ) (h : j ≤ a) : T j ≤ (1-t)^j := by
    induction j with
    | zero => simp [init]
    | succ j ih =>
      rw [pow_succ']
      exact (recurrence j h).trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le h)) hr)
  have hh (m : ℕ) : t * (∑ j ∈ range m, (1-t)^(j+1)) = (1-t)*(1-(1-t)^m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [← hh]
  apply mul_le_mul_of_nonneg_left _ ht
  exact sum_le_sum fun j hj => hp (j+1) (mem_range.mp hj)

theorem quantile_stay (a : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t < 1)
    (T : ℕ → ℝ) (init : T 0 = 1)
    (recurrence : ∀ j < a, T (j+1) ≤ (1-t)*T j)
    (drop : ℝ) (mean : drop * (1-t) = t * (∑ j ∈ range a, T (j+1))) :
    (1-t)^a ≤ 1-drop := by
  have h := tail_control a t ht hu.le T init recurrence
  rw [← mean, mul_comm (1-t)] at h
  linarith [le_of_mul_le_mul_right h (sub_pos.mpr hu)]

/-- The one-third slack persists after summing the CDF differences
over earlier indices. The statement allows indices of zero mass. -/
theorem high_end (a δ : ℝ) (_ha : 1 ≤ a) (hδ : 0 ≤ δ) (hδ' : δ*a ≤ 1)
    (U W : ℕ → ℝ) (k : ℕ)
    (hU : ∀ i ≤ k, 0 ≤ W i ∧ W i ≤ U i)
    (high : ∀ i ≤ k, 3*U i ≤ 2*(a+1)*W i)
    (tail : U k ≤ 4 * ∑ i ∈ range (k+1), W i)
    (p : ℝ) (hp : p*U k = ∑ i ∈ range (k+1), (W i - δ*(U i-W i)))
    (positive : 0 < U k) : 1/12 ≤ p := by
  have single (i : ℕ) (hi : i ≤ k) : W i / 3 ≤ W i - δ*(U i-W i) := by
    obtain ⟨hw,hw'⟩ := hU i hi
    have h : 3 * (U i-W i) ≤ 2*a*W i := by linarith [high i hi,hw]
    have hh := mul_le_mul_of_nonneg_left h hδ
    linarith [mul_le_mul_of_nonneg_right hδ' hw]
  have bound := Finset.sum_le_sum (s := range (k+1))
    fun i hi => single i (Nat.le_of_lt_succ (mem_range.mp hi))
  simp_rw [div_eq_mul_inv] at bound
  rw [← sum_mul, ← hp] at bound
  apply le_of_mul_le_mul_right _ positive
  linarith

/-- Uniform lower bound for the probability of remaining at an endpoint
after the conditioning step. -/
theorem power_lower {a : ℕ} (ha : 1 ≤ a) {t : ℝ} (_ht : 0 ≤ t)
    (hu : 2*((a:ℝ)+1)*t ≤ 3) : exp (-3) ≤ (1-t)^a := by
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : t < 1 := by nlinarith
  have hp := sub_pos.mpr h₂
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have h₃ : -3 ≤ (a:ℝ) * log (1-t) := by
    have h₄ : (a:ℝ) * ((1-t)⁻¹ - 1) ≤ 3 := by
      rw [mul_sub, mul_one, sub_le_iff_le_add, ← div_eq_mul_inv, div_le_iff₀ hp]
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ a)]
  simpa only [Real.exp_nat_mul, Real.exp_log hp] using Real.exp_le_exp.mpr h₃

/-- Aggregate good layers and the two disjoint-in-each-direction
exceptional injections. The input bounds are unnormalized mass inequalities. -/
theorem charge_layers {I : Type} (good left right : Finset I) (w g : I → ℝ)
    (W G : ℝ) (F : I → I) (hn : ∀ i, 0 ≤ w i)
    (wl : W = (∑ i ∈ good, w i) + (∑ i ∈ left, w i) + ∑ i ∈ right, w i)
    (gl : (∑ i ∈ good, g i) ≤ G)
    (gr : ∀ i ∈ good, exp (-8)*w i ≤ g i)
    (j : ∀ s ∈ [left,right], Set.InjOn F ↑s ∧ (∀ i ∈ s, F i ∈ good) ∧
      (∀ i ∈ s, w i ≤ 2 * exp 6 * w (F i))) :
    (exp (-8)/(1+4*exp 6))*W ≤ G := by
  classical
  have side (s : Finset I) (hs : s ∈ [left,right]) :
      ∑ i ∈ s, w i ≤ 2*exp 6 * ∑ i ∈ good, w i := by
    obtain ⟨inj, sub, price⟩ := j s hs
    have h : s.image F ⊆ good := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact sub i hi
    calc
      _ ≤ ∑ i ∈ s, 2*exp 6*w (F i) := sum_le_sum price
      _ = 2*exp 6 * ∑ i ∈ s.image F, w i := by rw [sum_image inj, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hn i)) (by positivity)
  have hw : W ≤ (1+4*exp 6) * ∑ i ∈ good, w i := by
    rw [wl]
    linarith [side left (by simp),side right (by simp)]
  have he := (sum_le_sum gr).trans gl
  rw [← Finset.mul_sum] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hw (exp_pos (-8)).le,
    mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1 + 4 * exp 6)]
end RectangleBath
