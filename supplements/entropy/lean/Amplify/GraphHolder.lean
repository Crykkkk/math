import Amplify.GraphBlock

/-! Integer exponents, including arbitrary zero entries in the tables of
extension counts. We prove the weighted Hölder step with the log-sum bound.
The middle exponent is one, as on the four-graph polynomial curve. -/
noncomputable section
namespace Amplify.Graph
open CQ

def Cmp (m n x a b c : ℕ) := x^(m+1+n) ≤ a^m * b * c^n

theorem cmp_scale {m n x a b c r : ℕ} (hr : 0 < r) :
    Cmp m n (r*x) (r*a) (r*b) (r*c) ↔ Cmp m n x a b c := by
  unfold Cmp
  rw [mul_pow,mul_pow,mul_pow,
    show r^m * a^m * (r*b) * (r^n*c^n) = r^(m+1+n) * (a^m*b*c^n) by
      rw [pow_add,pow_succ]; ring]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.pow_pos hr), Nat.mul_le_mul_left _⟩

theorem cmp_zero (m n a b c : ℕ) : Cmp m n 0 a b c := by
  unfold Cmp
  rw [Nat.zero_pow (by omega)]
  exact Nat.zero_le _

theorem cmp_log {m n x a b c : ℕ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Cmp m n x a b c ↔ ((m:ℝ)+1+n) * Real.log x ≤
      m * Real.log a + Real.log b + n * Real.log c := by
  unfold Cmp
  rw [← Nat.cast_le (α:=ℝ), ← Real.log_le_log_iff (by positivity) (by positivity),
    Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow]
  push_cast
  rfl

/-- Weighted Hölder for summing over arbitrary maps of a shared core. -/
theorem holder {T : Type} [Fintype T] {x a b c : T → ℕ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ i, Cmp m n (x i) (a i) (b i) (c i)) :
    Cmp m n (count x) (count a) (count b) (count c) := by
  by_cases hz : count x = 0
  · rw [hz]; exact cmp_zero _ _ _ _ _
  have hx := Nat.pos_of_ne_zero hz
  let μ := normal x hx
  have supp (i : T) (hi : 0 < μ.w i) : 0 < a i ∧ 0 < b i ∧ 0 < c i := by
    have hp := (Nat.pow_pos (n:=m+1+n) (hit_normal x hx i hi)).trans_le (h i)
    by_cases ha : a i = 0
    · simp [ha,Nat.zero_pow hm] at hp
    by_cases hb : b i = 0
    · simp [hb] at hp
    by_cases hc : c i = 0
    · simp [hc,Nat.zero_pow hn] at hp
    exact ⟨Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,Nat.pos_of_ne_zero hc⟩
  have ha : hit μ a := fun i hi => (supp i hi).1
  have hb : hit μ b := fun i hi => (supp i hi).2.1
  have hc : hit μ c := fun i hi => (supp i hi).2.2
  have e : ((m:ℝ)+1+n) * meanLog μ x ≤
      m * meanLog μ a + meanLog μ b + n * meanLog μ c := by
    simp only [meanLog,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases (μ.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    have hp := (cmp_log (hit_normal x hx i hi) (ha i hi) (hb i hi) (hc i hi)).mp (h i)
    linarith only [mul_le_mul_of_nonneg_left hp hi.le]
  apply (cmp_log hx (hit_count ha) (hit_count hb) (hit_count hc)).mpr
  have ex : value μ x = Real.log (count x) := value_normal _ hx
  rw [← ex]
  have ea := mul_le_mul_of_nonneg_left (value_bound ha) (Nat.cast_nonneg (α:=ℝ) m)
  have ec := mul_le_mul_of_nonneg_left (value_bound hc) (Nat.cast_nonneg (α:=ℝ) n)
  have eb := value_bound hb
  unfold value at ea eb ec ⊢
  linarith only [ea,eb,ec,e]

end Amplify.Graph
