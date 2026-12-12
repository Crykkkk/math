import RectangleBath.Coalescence

/-! A common uniform variable on nm atoms couples the uniform distributions
on two integer intervals with endpoints moving by at most one step. -/
noncomputable section
namespace RectangleBath
open Finset

lemma repeat_sum (f : ℕ → ℝ) (n m : ℕ) (hm : 0 < m) :
    (∑ i ∈ range (n*m), f (i/m)) = (m : ℝ) * ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have e : (∑ j ∈ range m, f ((n*m+j)/m)) = ∑ _ ∈ range m, f n := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.mul_comm n m, Nat.mul_add_div hm, Nat.div_eq_of_lt (mem_range.mp hj), add_zero]
    rw [e, sum_const, nsmul_eq_mul, card_range]

lemma repeat_avg (f : ℕ → ℝ) (n m : ℕ) (hm : 0 < m) :
    (∑ i ∈ range (n*m), f (i/m)) / ((n*m : ℕ) : ℝ) =
    (∑ j ∈ range n, f j) / (n : ℝ) := by
  rw [repeat_sum _ n m hm, Nat.cast_mul, mul_comm (n:ℝ)]
  exact mul_div_mul_left _ _ (by positivity)

lemma quotient_step {n m i : ℕ} (hn : 0 < n) (hm : 0 < m)
    (he : m = n+1) (hi : i < n*m) :
    i/m ≤ i/n ∧ i/n ≤ i/m+1 := by
  have h := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have l : i < (i/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  have s : i/m*m ≤ i := Nat.div_mul_le_self _ _
  constructor
  · exact (Nat.le_div_iff_mul_le hn).mpr
      ((Nat.mul_le_mul_left _ (show n ≤ m by omega)).trans s)
  · have : i/n < i/m+2 := (Nat.div_lt_iff_lt_mul hn).mpr (by
      rw [he] at l h ⊢
      nlinarith)
    omega

theorem interval_step {a b n m i : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h₁ : a ≤ b) (h₂ : b ≤ a+1) (h₃ : a+n ≤ b+m) (h₄ : b+m ≤ a+n+1)
    (hi : i < n*m) :
    a+i/m ≤ b+i/n ∧ b+i/n ≤ a+i/m+1 := by
  rcases lt_trichotomy n m with h|h|h
  · have := quotient_step hn hm (by omega) hi
    omega
  · subst m; omega
  · have := quotient_step hm hn (by omega) (by rw [Nat.mul_comm]; exact hi : i < m*n)
    omega

variable {Ω I : Type} [Fintype Ω] [DecidableEq I]
theorem interval_pairing (obs : Ω → I) (d : Ω → Ω → ℕ) (x y : Ω)
    {a b n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h₁ : a ≤ b) (h₂ : b ≤ a+1) (h₃ : a+n ≤ b+m) (h₄ : b+m ≤ a+n+1)
    (A B : ℕ → Ω)
    (hA : ∀ f, cond obs f x = (∑ i ∈ range n, f (A i)) / n)
    (hB : ∀ f, cond obs f y = (∑ i ∈ range m, f (B i)) / m)
    (edge : ∀ u < n, ∀ v < m, a+u ≤ b+v → b+v ≤ a+u+1 →
      (n = m → u = v) → A u = B v ∨ d (A u) (B v) = 1) : Pairing obs d x y := by
  refine ⟨n*m, Nat.mul_pos hn hm, fun i => A (i/m), fun i => B (i/n), ?_, ?_, ?_⟩
  · intro f
    exact (hA f).trans (repeat_avg (fun j => f (A j)) n m hm).symm
  · intro f
    rw [Nat.mul_comm n m]
    exact (hB f).trans (repeat_avg (fun j => f (B j)) m n hn).symm
  · intro i hi
    have h := interval_step hn hm h₁ h₂ h₃ h₄ hi
    exact edge _ ((Nat.div_lt_iff_lt_mul hm).mpr hi) _
      ((Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm]; exact hi)) h.1 h.2 (by intro e; rw [e])

theorem Pairing.reverse {obs : Ω → I} {d : Ω → Ω → ℕ} {x y : Ω}
    (p : Pairing obs d x y) (symm : ∀ a b, d a b = d b a) : Pairing obs d y x := by
  obtain ⟨k,hk,A,B,hA,hB,h⟩ := p
  refine ⟨k,hk,B,A,hB,hA,fun i hi => ?_⟩
  rw [symm (B i),eq_comm (a := B i)]
  exact h i hi
end RectangleBath
