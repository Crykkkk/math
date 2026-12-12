import Amplify.CQBase

/-! Finite log-sum inequalities used in the query comparison. -/
noncomputable section
namespace Amplify.CQ
open Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

def pushW (p : X → Y) (w : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if p x = y then w x else 0

theorem push_integral (p : X → Y) (w : X → ℝ) (g : Y → ℝ) :
    (∑ y, pushW p w y * g y) = ∑ x, w x * g (p x) := by
  simp only [pushW, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

omit [Fintype Y] in
theorem margin_cast (p : X → Y) (w : X → ℕ) (y : Y) :
    (margin p w y : ℝ) = pushW p (fun x => (w x : ℝ)) y := by
  simp [margin, pushW, apply_ite]

omit [Fintype Y] in
theorem margin_pos (p : X → Y) (w : X → ℕ) {x : X} (hx : 0 < w x) :
    0 < margin p w (p x) :=
  Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨x, Finset.mem_univ x, by simp [hx]⟩

def push (μ : Law X) (p : X → Y) : Law Y where
  w := pushW p μ.w
  nonneg _ := by
    apply Finset.sum_nonneg
    intro x _
    split
    · exact μ.nonneg x
    · exact le_rfl
  total := by simpa [μ.total] using push_integral p μ.w (fun _ => 1)

def hit (μ : Law X) (w : X → ℕ) : Prop :=
  ∀ x, 0 < μ.w x → 0 < w x

def meanLog (μ : Law X) (w : X → ℕ) : ℝ :=
  ∑ x, μ.w x * Real.log (w x)

def selfH (μ : Law X) : ℝ := ∑ x, μ.w x * (-Real.log (μ.w x))

def value (μ : Law X) (w : X → ℕ) : ℝ := selfH μ + meanLog μ w

def normal (w : X → ℕ) (h : 0 < count w) : Law X where
  w x := (w x : ℝ) / count w
  nonneg := by intro x; positivity
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_inv_cancel₀ (show (count w : ℝ) ≠ 0 by positivity)

theorem hit_normal (w : X → ℕ) (h : 0 < count w) : hit (normal w h) w := by
  intro x hx
  by_contra hn
  have hz := Nat.eq_zero_of_not_pos hn
  simp [normal, hz] at hx

theorem hit_count {μ : Law X} {w : X → ℕ} (h : hit μ w) :
    0 < count w := by
  by_contra hn
  have hw : ∀ x, μ.w x = 0 := by
    intro x
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · exact hx.symm
    · exact False.elim (hn (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨x,Finset.mem_univ _,h x hx⟩))
  have ht := μ.total
  simp [hw] at ht

theorem hit_push {μ : Law X} {w : X → ℕ} (h : hit μ w) (p : X → Y) :
    hit (push μ p) (margin p w) := by
  intro y hy
  by_contra hn
  have hz : ∀ x, p x = y → μ.w x = 0 := by
    intro x he
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · exact hx.symm
    · subst y
      exact False.elim (hn (margin_pos p w (h x hx)))
  have he : (push μ p).w y = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    split
    · exact hz x ‹p x = y›
    · rfl
  exact lt_irrefl _ (he ▸ hy : (0:ℝ) < 0)

theorem push_at (μ : Law X) (p : X → Y) (x : X) :
    (push μ p).w (p x) = μ.mass (Obs.read p) x := by
  simp [push, pushW, Law.mass, eq_comm]

theorem selfH_push (μ : Law X) (p : X → Y) :
    selfH (push μ p) = μ.H (Obs.read p) := by
  unfold selfH
  change (∑ y, pushW p μ.w y * (-Real.log ((push μ p).w y))) = _
  rw [push_integral p μ.w (fun y => -Real.log ((push μ p).w y))]
  simp only [push_at, Law.H]

theorem meanLog_push (μ : Law X) (p : X → Y) (u : Y → ℕ) :
    meanLog (push μ p) u = meanLog μ (fun x => u (p x)) :=
  push_integral p μ.w (fun y => Real.log (u y))

theorem meanLog_mul {μ : Law X} {u v : X → ℕ} (hu : hit μ u) (hv : hit μ v) :
    meanLog μ (fun x => u x * v x) = meanLog μ u + meanLog μ v := by
  unfold meanLog
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  have hux : (u x : ℝ) ≠ 0 := by exact_mod_cast (hu x hx).ne'
  have hvx : (v x : ℝ) ≠ 0 := by exact_mod_cast (hv x hx).ne'
  rw [Nat.cast_mul, Real.log_mul hux hvx, mul_add]

theorem meanLog_pow (μ : Law X) (u : X → ℕ) (k : ℕ) :
    meanLog μ (fun x => u x ^ k) = (k : ℝ) * meanLog μ u := by
  simp only [meanLog, Nat.cast_pow, Real.log_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem value_normal (w : X → ℕ) (h : 0 < count w) :
    value (normal w h) w = Real.log (count w) := by
  let μ := normal w h
  have hw : hit μ w := hit_normal w h
  change selfH μ + meanLog μ w = _
  unfold selfH meanLog
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ x, μ.w x * Real.log (count w) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases (μ.nonneg x).eq_or_lt with hx | hx
      · simp [← hx]
      have hux : (w x : ℝ) ≠ 0 := by exact_mod_cast (hw x hx).ne'
      have hcounts : (count w : ℝ) ≠ 0 := by positivity
      have he : Real.log (μ.w x) = Real.log (w x) - Real.log (count w) :=
        Real.log_div hux hcounts
      rw [he]
      ring
    _ = _ := by rw [← Finset.sum_mul, μ.total, one_mul]

private theorem point_logsum {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    a * (-Real.log a) + a * Real.log b -
      (a * (-Real.log c) + a * Real.log d) ≤ b * (c / d) - a := by
  have ht := div_pos hc hd
  have hu := mul_pos hb ht
  have hs := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hu ha)) ha.le
  rw [Real.log_div hu.ne' ha.ne', Real.log_mul hb.ne' ht.ne',
    Real.log_div hc.ne' hd.ne', mul_sub a (_ / _) 1,
    mul_div_cancel₀ _ ha.ne'] at hs
  linarith only [hs]

/-- The log-sum inequality under arbitrary grouping by a map. -/
theorem value_push {μ : Law X} {w : X → ℕ} (h : hit μ w) (p : X → Y) :
    value μ w ≤ value (push μ p) (margin p w) := by
  let ν := push μ p
  let v := margin p w
  let r (y : Y) := ν.w y / v y
  have total : (∑ x, (w x : ℝ) * r (p x)) ≤ 1 := by
    rw [← push_integral p (fun x => (w x : ℝ)) r, ← ν.total]
    apply Finset.sum_le_sum
    intro y _
    rw [← margin_cast]
    change (v y : ℝ) * (ν.w y / v y) ≤ ν.w y
    by_cases hy : (v y : ℝ) = 0
    · rw [hy, zero_mul]
      exact ν.nonneg _
    · exact le_of_eq (mul_div_cancel₀ _ hy)
  have pt (x : X) :
      μ.w x * (-Real.log (μ.w x)) + μ.w x * Real.log (w x) -
        (μ.w x * (-Real.log (ν.w (p x))) + μ.w x * Real.log (v (p x))) ≤
      (w x : ℝ) * r (p x) - μ.w x := by
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · simp only [← hx, zero_mul, add_zero, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ν.nonneg _) (Nat.cast_nonneg _))
    have hv := margin_pos p w (h x hx)
    have hp : 0 < ν.w (p x) := by
      unfold ν
      rw [push_at]
      exact μ.mass_pos_of_w_pos _ hx
    exact point_logsum hx (by exact_mod_cast h x hx) hp (by exact_mod_cast hv)
  have hl := Finset.sum_le_sum (s := Finset.univ) fun x _ => pt x
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, μ.total] at hl
  have hs : selfH ν = ∑ x, μ.w x * (-Real.log (ν.w (p x))) :=
    push_integral p μ.w (fun y => -Real.log (ν.w y))
  change selfH μ + meanLog μ w ≤ selfH ν + meanLog (push μ p) v
  rw [hs, meanLog_push]
  exact sub_nonpos.mp (hl.trans (sub_nonpos.mpr total))

theorem value_bound {μ : Law X} {w : X → ℕ} (h : hit μ w) :
    value μ w ≤ Real.log (count w) := by
  refine (value_push h (fun _ => ())).trans ?_
  simp [value, selfH, meanLog, push, pushW, μ.total, count, margin]

theorem projected_bound {μ : Law X} {u : Y → ℕ} (p : X → Y) (k : ℕ)
    (h : hit μ (fun x => u (p x))) :
    μ.H (Obs.read p) + (k : ℝ) * meanLog μ (fun x => u (p x)) ≤
      Real.log (count fun y => (u y)^k) := by
  have hu : hit (push μ p) (fun y => u y ^ k) := by
    intro y hy
    apply pow_pos
    by_contra hn
    have hz : (push μ p).w y = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      split
      · rcases (μ.nonneg x).eq_or_lt with hx | hx
        · exact hx.symm
        · subst y
          exact False.elim (hn (h x hx))
      · rfl
    exact lt_irrefl _ (hz ▸ hy : (0:ℝ) < 0)
  have he := value_bound hu
  rw [value, selfH_push, meanLog_pow, meanLog_push] at he
  exact he

end Amplify.CQ
