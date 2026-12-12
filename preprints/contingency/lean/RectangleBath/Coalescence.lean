import RectangleBath.Fibers
import Mathlib.Algebra.BigOperators.Intervals

/-! Entropy factorization from couplings on a finite connected graph.
A scan has one coalescing projection at each edge. The other projections
only need to preserve adjacency or equality in a finite uniform coupling.
The proof uses strict contraction for q > b-1, then removes the slack. -/
noncomputable section
open Real Finset
namespace RectangleBath

variable {Ω I ι : Type} [Fintype Ω] [DecidableEq I]

inductive Route (d : Ω → Ω → ℕ) : Ω → Ω → ℕ → Prop where
  | nil (x : Ω) : Route d x x 0
  | cons {x y z : Ω} {n : ℕ} : d x y = 1 → Route d y z n → Route d x z (n+1)

omit [Fintype Ω] in
theorem Route.extend {d : Ω → Ω → ℕ} {g : Ω → ℝ} {L : ℝ}
    (h : ∀ x y, d x y = 1 → g x - g y ≤ L)
    {x y : Ω} {n : ℕ} (p : Route d x y n) : g x - g y ≤ L * (n : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y z n e _ ih =>
    push_cast
    linarith [h x y e]

def Pairing (obs : Ω → I) (d : Ω → Ω → ℕ) (x y : Ω) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ A B : ℕ → Ω,
    (∀ f : Ω → ℝ, cond obs f x = (∑ i ∈ range k, f (A i)) / k) ∧
    (∀ f : Ω → ℝ, cond obs f y = (∑ i ∈ range k, f (B i)) / k) ∧
    (∀ i < k, A i = B i ∨ d (A i) (B i) = 1)

theorem Pairing.log_bound {obs : Ω → I} {d : Ω → Ω → ℕ} {x y : Ω}
    (p : Pairing obs d x y) {f : Ω → ℝ} (hf : Pos f) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u v, d u v = 1 → log (f u) - log (f v) ≤ L) :
    log (cond obs f x) - log (cond obs f y) ≤ L := by
  obtain ⟨k,hk,A,B,hA,hB,rel⟩ := p
  rw [sub_le_iff_le_add, ← exp_le_exp, exp_log (cond_pos obs hf _), exp_add,
      exp_log (cond_pos obs hf _), hA, hB, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  have he : log (f (A i)) - log (f (B i)) ≤ L := by
    rcases rel i (mem_range.mp hi) with e|e
    · simpa [e] using hL
    · exact h _ _ e
  have hh := exp_le_exp.mpr (sub_le_iff_le_add.mp he)
  simpa only [exp_add, exp_log (hf _)] using hh

variable [Fintype ι] [Nonempty ι] [Nonempty Ω]

theorem coalescing_scan (O : ι → Ω → I) (d : Ω → Ω → ℕ)
    (paths : ∀ x y, Route d x y (d x y))
    (meet : ∀ x y, d x y = 1 → ∃ i, O i x = O i y)
    (couple : ∀ i x y, d x y = 1 → Pairing (O i) d x y)
    {f : Ω → ℝ} (hf : Dens (uniform Ω) f) :
    H (uniform Ω) f ≤ ∑ i, (H (uniform Ω) f - H (uniform Ω) (cond (O i) f)) := by
  classical
  let S := observations O
  let b : ℝ := Fintype.card ι
  have hb : 1 ≤ b := by unfold b; exact_mod_cast Fintype.card_pos (α := ι)
  let a := fun i x => |log (S.P i f x)|
  let L₀ : ℝ := 2 * ∑ i, ∑ x, a i x
  have hp (i : ι) (x : Ω) : 0 ≤ a i x := abs_nonneg _
  have hsum (i : ι) : 0 ≤ ∑ x, a i x := sum_nonneg fun x _ => hp i x
  have hL₀ : 0 ≤ L₀ := mul_nonneg (by norm_num) (sum_nonneg fun i _ => hsum i)
  have hstart (i : ι) (x y : Ω) :
      log (S.P i f x) - log (S.P i f y) ≤ L₀ * (d x y : ℝ) := by
    refine Route.extend (g := fun z => log (S.P i f z)) ?_ (paths x y)
    intro u v _
    have hs (z : Ω) : a i z ≤ ∑ j, ∑ t, a j t :=
      (single_le_sum (f := a i) (fun x _ => hp i x) (mem_univ z)).trans
        (single_le_sum (f := fun j => ∑ t, a j t) (fun j _ => hsum j) (mem_univ i))
    have hu := (le_abs_self (log (S.P i f u))).trans (hs u)
    have hv := (neg_le_abs (log (S.P i f v))).trans (hs v)
    unfold L₀
    linarith
  let D : ℝ := ∑ x, ∑ y, (d x y : ℝ)
  have db (_ : ι) (x y : Ω) : (d x y : ℝ) ≤ D := by
    unfold D
    refine le_trans (single_le_sum (f := fun z => (d x z : ℝ))
      (fun _ _ => by positivity) (mem_univ y)) ?_
    exact single_le_sum (f := fun w => ∑ z, (d w z : ℝ))
      (fun _ _ => by positivity) (mem_univ x)
  have aux (q : ℝ) (hq' : b-1 < q) : ∑ i, H (uniform Ω) (S.P i f) ≤ q * H (uniform Ω) f := by
    have hq : 0 < q := by linarith
    let r := (b-1)/q
    have hr : 0 ≤ r := div_nonneg (by linarith) hq.le
    have hr' : r < 1 := (div_lt_one hq).mpr hq'
    refine S.factor hq hr hr' (D := D) (by unfold D; positivity)
      (fun _ x y => (d x y : ℝ)) db ?_ hf hL₀ hstart
    intro g _ L hL hg i x y
    refine Route.extend (g := fun z => log (S.P i (S.tilt q g) z)) ?_ (paths x y)
    intro u v huv
    refine (couple i u v huv).log_bound (S.tilt_dens q g).1 (mul_nonneg hr hL) ?_
    intro s t e
    obtain ⟨j,hj⟩ := meet s t e
    have weight : S.V g s - S.V g t ≤ (b-1)*L := by
      let F (k : ι) := log (S.P k g s) - log (S.P k g t)
      have zero : F j = 0 := by
        change log (cond (O j) g s) - log (cond (O j) g t) = 0
        rw [cond_same _ hj, sub_self]
      have hsum' : ∑ k ∈ univ.erase j, F k ≤ ∑ _ ∈ univ.erase j, L := by
        apply sum_le_sum
        intro k _
        simpa only [F,e,Nat.cast_one,mul_one] using hg k s t
      rw [sum_erase_eq_sub (mem_univ j), zero, sub_zero, sum_const, nsmul_eq_mul,
        card_erase_of_mem (mem_univ j), card_univ,
        Nat.cast_sub (show 1 ≤ Fintype.card ι from Fintype.card_pos), Nat.cast_one] at hsum'
      simpa only [Scan.V, F, sum_sub_distrib, b] using hsum'
    rw [Scan.tilt, Scan.tilt, log_div (exp_pos _).ne' (S.Zpos _ _).ne',
      log_div (exp_pos _).ne' (S.Zpos _ _).ne', log_exp, log_exp,
      sub_sub_sub_cancel_right, ← sub_div, show r * L = (b-1)*L/q from div_mul_eq_mul_div _ _ _]
    exact div_le_div_of_nonneg_right weight hq.le
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  change H (uniform Ω) f ≤ b*H (uniform Ω) f - ∑ i, H (uniform Ω) (S.P i f)
  by_contra! hn
  let z := H (uniform Ω) f
  let v := ∑ i, H (uniform Ω) (S.P i f)
  have hz : 0 ≤ z := H_nonneg _ hf
  have hd : 0 < v-(b-1)*z := by unfold z v; linarith
  let ε := (v-(b-1)*z)/(z+1)
  have ep : 0 < ε := div_pos hd (by linarith)
  have he : ε*(z+1) = v-(b-1)*z := div_mul_cancel₀ _ (by linarith)
  have h : v ≤ (b-1+ε)*z := aux _ (by linarith)
  linarith

end RectangleBath
