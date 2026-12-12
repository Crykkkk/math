import RectangleBath.Spectral
import Mathlib.Tactic.FieldSimp

/-!
Algebraic parts of the general margin-independent gap proof. The inputs
are local inequalities from the paper, not a formalization of the full
auxiliary graph, of its embeddings, or of the continuous smoothing lemma.
-/
noncomputable section
namespace RectangleBath.Compression
open Finset

/-- Pointwise boundary absorption after a random transfer. -/
lemma donor (x y c : ℝ) :
    (x-c)^2 ≤ 2*(x-y)^2 + 2*(y-c)^2 := by
  nlinarith [sq_nonneg (x-2*y+c)]

/-- The two possible encoders cannot both yield a dependent column. -/
lemma encoder {V : Type} [AddCommGroup V] (S : AddSubgroup V)
    {x y : V} (h : x-y ∉ S) : x ∉ S ∨ y ∉ S := by
  by_contra! hn
  exact h (S.sub_mem hn.1 hn.2)

/-- For each time index the second endpoint is a certificate, so this
bound needs no factor for the size of a heat-bath ray. -/
lemma count_paths {Ω K : Type} [Fintype Ω] [Fintype K]
    (P : Finset (Ω × Ω)) (code : (Ω × Ω) → K × Ω)
    (decode : ∀ a ∈ P, ∀ b ∈ P, code a = code b → a = b) :
    P.card ≤ Fintype.card K * Fintype.card Ω := by
  classical
  have h : Set.InjOn code ↑P := fun ha hx hy by' h => decode ha hx hy by' h
  rw [← Finset.card_image_of_injOn h, ← Fintype.card_prod]
  exact Finset.card_le_univ _

/-- One unit of mass at a bad point, iterated through the same number
of substochastic steps at all starting states. -/
theorem dilute {Ω : Type} [Fintype Ω] (p : ℕ → Ω → ℝ)
    (K : ℕ → Ω → Ω → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (init : ∀ y, p 0 y ≤ 1) (nonneg : ∀ t x y, 0 ≤ K t x y)
    (incoming : ∀ t y, ∑ x, K t x y ≤ r)
    (recurrence : ∀ t y, p (t+1) y = ∑ x, p t x * K t x y)
    (n : ℕ) (y : Ω) : p n y ≤ r^n := by
  induction n generalizing y with
  | zero => rw [pow_zero]; exact init y
  | succ n ih =>
    rw [recurrence, pow_succ]
    calc
      _ ≤ ∑ x, r^n * K n x y :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (ih x) (nonneg n x y)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                     (incoming n y) (pow_nonneg hr _)

/-- Unnormalized variance inequality after summing the two path
comparisons and the defect-to-completion lift. -/
lemma lift {V W D H d U : ℝ} (hd : 1 ≤ d) (hu : 1 ≤ U)
    (hw : 0 ≤ W) (hD : 0 ≤ D)
    (aux : V - W ≤ 2*d*U^2*H)
    (path : H ≤ 12*d^4*(2*W+36*D)) :
    V ≤ 2^10*d^5*U^2*(D+W) := by
  have hd1 : (1:ℝ) ≤ d^5 := one_le_pow₀ hd
  have hu1 : (1:ℝ) ≤ U^2 := one_le_pow₀ hu
  have h1 := one_le_mul_of_one_le_of_one_le hd1 hu1
  have h2 := le_mul_of_one_le_left hw h1
  have h3 := mul_le_mul_of_nonneg_left path (show 0 ≤ 2*d*U^2 by
    have : 0 < d := by linarith
    positivity)
  have h4 := mul_nonneg (zero_le_one.trans h1) hD
  linarith only [aux,h2,h3,h4,hw]

/-- Dispersion, residual comparison and absorption. -/
theorem absorb {A V D W B r : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V)
    (comp : V ≤ A * (D+W)) (res : W ≤ B*D+r*V) (ret : 2*A*r ≤ 1) :
    V ≤ 2*A*(1+B)*D := by
  linarith [mul_le_mul_of_nonneg_left res hA, mul_le_mul_of_nonneg_right ret hV]

/-- The precise exponents and constants in the case of a bounded block. -/
theorem bounded_block {d V D W : ℝ} (hd : 128 ≤ d) (hD : 0 ≤ D)
    (comp : V ≤ 2^76*d^27*(D+W)) (localV : W ≤ 2^55*D) :
    V ≤ d^48*D := by
  have hp : 0 < d := by linarith
  have hb : (2:ℝ)^76*(1+2^55) ≤ d^21 := by
    exact le_trans (by norm_num : (2:ℝ)^76*(1+2^55) ≤ 128^21)
      (pow_le_pow_left₀ (by norm_num) hd 21)
  calc
    _ ≤ 2^76*d^27*(D+2^55*D) := comp.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl localV) (by positivity))
    _ = 2^76*(1+2^55)*(d^27*D) := by ring
    _ ≤ d^21*(d^27*D) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

theorem large_block {d V D W : ℝ} (hd : 128 ≤ d) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (comp : V ≤ 2^76*d^27*(D+W))
    (localV : W ≤ (2^18*d^7+8*5^2*d)*D + 2*d*(1/(2^17*d^6))^5*V) :
    V ≤ d^48*D := by
  have hp : 0 < d := by linarith
  have h1 : 1 ≤ d := by linarith
  have ret : 2*(2^76*d^27)*(2*d*(1/(2^17*d^6))^5) ≤ 1 := by
    have eq : 2*(2^76*d^27)*(2*d*(1/(2^17*d^6))^5) = 1/(128*d^2) := by
      field_simp
      ring
    rw [eq, div_le_iff₀ (by positivity)]
    nlinarith
  have h := absorb (by positivity) hV comp localV ret
  have h7 : 1 ≤ d^7 := one_le_pow₀ h1
  have h8 : d ≤ d^7 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 7)
  have small : 1+(2^18*d^7+8*5^2*d) ≤ 2^19*d^7 := by linarith
  have bg : (2:ℝ)^96 ≤ d^14 := by
    exact le_trans (by norm_num : (2:ℝ)^96 ≤ 128^14)
      (pow_le_pow_left₀ (by norm_num) hd 14)
  calc
    _ ≤ _ := h
    _ ≤ 2*(2^76*d^27)*(2^19*d^7)*D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small (by positivity)) hD
    _ = 2^96*(d^34*D) := by ring
    _ ≤ d^14*(d^34*D) := mul_le_mul_of_nonneg_right bg (by positivity)
    _ = _ := by ring

/-- Local cancellation of neighboring second moments, without a
conductance or minimum-mass bound. -/
theorem flux {F x y u v : ℝ} (_hx : 0 < x) (_hy : 0 < y) :
    2*(F/x)*(F/y) - (F/x-u)^2 - (F/y+v)^2 ≤
    2*F / max x y * (u-v) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h, mul_div_assoc]
    nlinarith [sq_nonneg v, sq_nonneg (F/x-F/y-u)]
  · rw [max_eq_left h, mul_div_assoc]
    nlinarith [sq_nonneg u, sq_nonneg (F/x-F/y-v)]
end RectangleBath.Compression
