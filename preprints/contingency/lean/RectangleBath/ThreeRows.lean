import RectangleBath.Fibers
import RectangleBath.Channel

/-!
From certificates for the conditional two-row products to the entropy
factorization of a uniform three-row state space. The observation of a
state is a whole row, possibly with a nontrivial fiber. A chain concatenates
one-step comparisons and accounts for their lengths.
-/
noncomputable section
open Real Finset
namespace RectangleBath

inductive Chain (L c : ℝ) : ℝ → ℝ → ℕ → Prop where
 | same (a : ℝ) : Chain L c a a 0
 | unit {a b : ℝ} : 0 < a → 0 < b → Cert L c a b → Chain L c a b 1
 | flip {a b : ℝ} {n : ℕ} : Chain L c a b n → Chain L c b a n
 | join {a b d : ℝ} {m n : ℕ} :
    Chain L c a b m → Chain L c b d n → Chain L c a d (m+n)

theorem Chain.bound {L c A B : ℝ} {n : ℕ} (hc : 0 < c) (hc' : c ≤ 1)
    (hl : 0 ≤ L) (h : Chain L c A B n) :
    |log A - log B| ≤ (2-c/3)*L*n := by
  induction h with
  | same a => simp
  | unit ha hb h => simpa using h.bound hc hc' hl ha hb
  | flip _ ih => rwa [abs_sub_comm]
  | @join a b d m n _ _ ih ij =>
    rw [Nat.cast_add, mul_add]
    exact (abs_sub_le (log a) (log b) (log d)).trans (add_le_add ih ij)

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq I]
abbrev R := Fin 3
variable (O : R → Ω → I) (d : R → Ω → Ω → ℕ)
def residual (u : R → Ω → ℝ) (i : R) (x : Ω) : ℝ :=
  exp ((∑ j, u j x) - u i x)
def rowAvg (u : R → Ω → ℝ) (i : R) (x : Ω) : ℝ :=
  cond (O i) (residual u i) x

/-- Geometric input. For each row, compare averages of a product over the two
remaining rows at distance d via d one-step mass certificates. -/
def Comparison (c : ℝ) : Prop :=
  ∀ (L : ℝ), 0 ≤ L → ∀ (u : R → Ω → ℝ),
    (∀ i x y, O i x = O i y → u i x = u i y) →
    (∀ i x y, u i x - u i y ≤ L * (d i x y : ℝ)) →
    ∀ i x y, Chain L c (rowAvg O u i x) (rowAvg O u i y) (d i x y)

def pot (q : ℝ) (f : Ω → ℝ) (i : R) (x : Ω) :=
  log (cond (O i) f x) / q

theorem tilt_log (q : ℝ) (f : Ω → ℝ) (i : R) (x : Ω) :
    log (cond (O i) ((observations O).tilt q f) x) =
      -log ((observations O).Z q f) + (pot O q f i x +
        log (rowAvg O (pot O q f) i x)) := by
  let S := observations O
  let u := pot O q f
  have hu (y z : Ω) (e : O i y = O i z) : exp (u i y) = exp (u i z) := by
    unfold u pot
    rw [cond_same _ e]
  have he : S.tilt q f = (fun y => (S.Z q f)⁻¹ * (exp (u i y) * residual u i y)) := by
    funext y
    have hv : (∑ j, u j y) = S.V f y / q := by
      simp only [u, pot, S, Scan.V, observations, div_eq_mul_inv, Finset.sum_mul]
    rw [residual, ← Real.exp_add, add_sub_cancel, hv, Scan.tilt, div_eq_mul_inv, mul_comm]
  have hp : Pos (residual u i) := fun _ => exp_pos _
  change log (cond (O i) (S.tilt q f) x) = _
  rw [he, cond_scale, cond_factor _ _ _ hu,
      log_mul (inv_pos.mpr (S.Zpos q f)).ne'
        (mul_pos (exp_pos _) (cond_pos _ hp x)).ne',
      log_inv, log_mul (exp_pos _).ne' (cond_pos _ hp x).ne', log_exp]
  rfl

theorem three_rows {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hzero : ∀ i x y, d i x y = 0 → O i x = O i y)
    (hcomp : Comparison O d c)
    {f : Ω → ℝ} (hf : Dens (uniform Ω) f) :
    c/6 * H (uniform Ω) f ≤
      ∑ i, (H (uniform Ω) f - H (uniform Ω) (cond (O i) f)) := by
  let q : ℝ := 3-c/6
  let r : ℝ := (3-c/3)/q
  have hq : 0 < q := by unfold q; linarith
  have hr : 0 ≤ r := div_nonneg (by linarith) hq.le
  have hr' : r < 1 := (div_lt_one hq).mpr (by unfold q; linarith)
  let S := observations O
  let a := fun i x => |log (S.P i f x)|
  let L₀ : ℝ := 2 * ∑ i, ∑ x, a i x
  have hp (i : R) (x : Ω) : 0 ≤ a i x := abs_nonneg _
  have hsum (i : R) : 0 ≤ ∑ x, a i x := sum_nonneg fun x _ => hp i x
  have hL₀ : 0 ≤ L₀ := mul_nonneg (by norm_num) (sum_nonneg fun i _ => hsum i)
  have hstart (i : R) (x y : Ω) :
      log (S.P i f x) - log (S.P i f y) ≤ L₀ * (d i x y : ℝ) := by
    by_cases h : d i x y = 0
    · change log (cond (O i) f x) - log (cond (O i) f y) ≤ _
      rw [cond_same _ (hzero i x y h), sub_self, h, Nat.cast_zero, mul_zero]
    have hd : 1 ≤ (d i x y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hs (z : Ω) : a i z ≤ ∑ j, ∑ t, a j t :=
      (single_le_sum (f := a i) (fun x _ => hp i x) (mem_univ z)).trans
        (single_le_sum (f := fun j => ∑ t, a j t) (fun j _ => hsum j) (mem_univ i))
    refine le_trans ?_ (le_mul_of_one_le_right hL₀ hd)
    have hx := (le_abs_self (log (S.P i f x))).trans (hs x)
    have hy := (neg_le_abs (log (S.P i f y))).trans (hs y)
    unfold L₀
    linarith
  let D : ℝ := ∑ i, ∑ x, ∑ y, (d i x y : ℝ)
  have db (i : R) (x y : Ω) : (d i x y : ℝ) ≤ D := by
    unfold D
    refine le_trans (single_le_sum (f := fun z => (d i x z : ℝ))
      (fun _ _ => by positivity) (mem_univ y)) ?_
    refine le_trans (single_le_sum (f := fun w => ∑ z, (d i w z : ℝ))
      (fun _ _ => by positivity) (mem_univ x)) ?_
    exact single_le_sum (f := fun t => ∑ w, ∑ z, (d t w z : ℝ))
      (fun _ _ => by positivity) (mem_univ i)
  have hh : ∑ i, H (uniform Ω) (S.P i f) ≤ q * H (uniform Ω) f := by
    refine S.factor hq hr hr' (D := D) (by unfold D; positivity)
      (fun i x y => (d i x y : ℝ)) db ?_ hf hL₀ hstart
    intro g _ L hL hb i x y
    let u := pot O q g
    have hu (j : R) (s t : Ω) (h : O j s = O j t) : u j s = u j t := by
      unfold u pot
      rw [cond_same _ h]
    have hul (j : R) (s t : Ω) : u j s - u j t ≤ L/q * (d j s t : ℝ) := by
      unfold u pot
      rw [← sub_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hb j s t) hq.le
    have hpos := div_nonneg hL hq.le
    have he := (abs_le.mp ((hcomp _ hpos u hu hul i x y).bound hc hc' hpos)).2
    change log (cond (O i) (S.tilt q g) x) - log (cond (O i) (S.tilt q g) y) ≤ _
    unfold S
    rw [tilt_log, tilt_log]
    have alg : r * L * (d i x y : ℝ) =
        L / q * d i x y + (2-c/3)*(L/q)*d i x y := by unfold r; ring
    rw [alg]
    unfold u at he hul
    linarith [hul i x y]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, show Fintype.card R = 3 from rfl,
    nsmul_eq_mul]
  change (∑ i, H (uniform Ω) (cond (O i) f)) ≤ q * H (uniform Ω) f at hh
  unfold q at hh
  push_cast
  linarith

end RectangleBath
