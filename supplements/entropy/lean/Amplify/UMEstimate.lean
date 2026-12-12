import Amplify.UMPartial

/-! Uniform error of a truncated prefix expansion. The recurrence absorbs one half of the next error per level. -/
noncomputable section
namespace Amplify.U.Tree
open Classical Finset
variable {B J : Type} (bit : B → J → Bool) {D : List B → Prop}
variable [Fintype B] [Nonempty B] {A : ℕ} {δ F : ℝ} {x : Option J → ℝ} {m t : ℕ}

def oneCost (A : ℕ) (δ F : ℝ) (t d : ℕ) : ℝ :=
  (A:ℝ) * ((d:ℝ)+2) * (4096*δ) + ((1/2:ℝ)^t * F + ((d:ℝ)+4) * (4096*δ))

def treeCost (A : ℕ) (δ F : ℝ) (t d n : ℕ) : ℝ :=
  (1/2:ℝ)^n * F + 2*(1/2:ℝ)^t * F +
    (2*(A:ℝ)*((d:ℝ)+3) + 2*((d:ℝ)+5)) * (4096*δ)

theorem treeCost_succ (A : ℕ) (δ F : ℝ) (t d n : ℕ) :
    treeCost A δ F t d (n+1) =
      oneCost A δ F t d + 1/2 * treeCost A δ F t (d+1) n := by
  simp only [treeCost,oneCost,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem treeCost_root (A : ℕ) (δ F : ℝ) (n : ℕ) :
    treeCost A δ F n 0 n = (factor A:ℝ)*δ + (1/2:ℝ)^n * (3*F) := by
  simp only [treeCost,factor,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero]
  ring

theorem q_ge_one (B : Type) [Fintype B] [Nonempty B] : (1:ℝ) ≤ (q B : ℝ) := by
  have h := Fintype.card_pos (α:=B)
  exact_mod_cast (show 1 ≤ q B by unfold q; omega)

theorem q_pos (B : Type) [Fintype B] [Nonempty B] : 0 < (q B : ℝ) :=
  zero_lt_one.trans_le (q_ge_one B)

omit [Nonempty B] in
theorem local_bound (p : Approx bit D A δ F x m t) (dnn : 0 ≤ δ) (fnn : 0 ≤ F)
    (w : List B) (hw : w.length < m) (i : Option J) :
    |(q B : ℝ) * p.W w i - (localMass bit D p.input w i +
      ∑ b, child bit b (p.W (w ++ [b])) i)| ≤ oneCost A δ F t w.length := by
  have h₁ : 0 ≤ (1/2:ℝ)^t * F + (w.length + 4 : ℝ) * (4096*δ) := by positivity
  have h₂ : 0 ≤ (A:ℝ) * (w.length + 2 : ℝ) * (4096*δ) := by positivity
  cases i with
  | none =>
    simp only [localMass,Pi.smul_apply,ray,smul_eq_mul,mul_one,child_none,oneCost]
    by_cases e : D w
    · rw [if_pos e]
      exact (p.mass w hw).trans (le_add_of_nonneg_right h₁)
    · rw [if_neg e]
      have h := abs_le.mp (p.mass w hw)
      have hn := (p.inp w hw).1
      have hb := p.bad w hw e
      rw [abs_le]
      constructor <;> linarith only [h,hn,hb,h₁]
  | some j =>
    simp only [localMass,Pi.smul_apply,ray,xi,smul_eq_mul,mul_zero,zero_add,child_some,
      div_eq_mul_inv, ← Finset.sum_mul,oneCost]
    have h := abs_le.mp (p.digit w hw j)
    rw [abs_le]
    constructor <;> linarith only [h,h₁,h₂]

omit [Nonempty B] in
theorem sum_bound {a b : B → ℝ} {c : ℝ} (h : ∀ i, |a i - b i| ≤ c) :
    |(∑ i, a i) - ∑ i, b i| ≤ (Fintype.card B:ℝ) * c := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=univ) (fun i _ => h i))

theorem scaled_bound {X Y l c e : ℝ} {a b : B → ℝ} (ep : 0 ≤ e)
    (h₀ : |(q B:ℝ) * X - (l + ∑ i, a i)| ≤ e)
    (h₁ : ∀ i, |a i - b i| ≤ c)
    (hy : Y = (q B:ℝ)⁻¹ * (l + ∑ i, b i)) :
    |X - Y| ≤ e + 1/2*c := by
  have hq := q_pos B
  have hc := sum_bound h₁
  have hmul := le_mul_of_one_le_left ep (q_ge_one B)
  apply le_of_mul_le_mul_left _ hq
  rw [← abs_of_pos hq, ← abs_mul,abs_of_pos hq,mul_sub,hy,mul_inv_cancel_left₀ hq.ne']
  have ca : (Fintype.card B:ℝ) * c = (q B:ℝ) * (1/2*c) := by
    simp only [q,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [ca] at hc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp hc,hmul]

theorem prefix_bound (p : Approx bit D A δ F x m t) (dnn : 0 ≤ δ) (fnn : 0 ≤ F)
    (w : List B) (n : ℕ) (hw : w.length + n ≤ m) (i : Option J) :
    |p.W w i - prefixSum bit D p.input w n i| ≤ treeCost A δ F t w.length n := by
  induction n generalizing w i with
  | zero =>
    have h := p.bounds w (by omega) i
    simp only [prefixSum,Pi.zero_apply,sub_zero,abs_of_nonneg h.1,treeCost,pow_zero,one_mul]
    exact h.2.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  | succ n ih =>
    rw [treeCost_succ]
    apply scaled_bound (B:=B) (a:=fun b => child bit b (p.W (w ++ [b])) i)
      (b:=fun b => child bit b (prefixSum bit D p.input (w ++ [b]) n) i)
      (l:=localMass bit D p.input w i) (by unfold oneCost; positivity)
      (local_bound bit p dnn fnn w (by omega) i)
    · intro b
      apply child_contraction
      intro j
      have e : (w ++ [b]).length = w.length + 1 := by simp
      simpa only [e] using ih (w ++ [b]) (by omega) j
    · rw [prefixSum,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Finset.sum_apply]


end Amplify.U.Tree

