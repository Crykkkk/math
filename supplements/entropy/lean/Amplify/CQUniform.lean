import Amplify.CQKL

/-! Exact counting on the support of a translation-invariant observation. -/
noncomputable section
namespace Amplify.CQ
open Classical

variable {X Y Z : Type}

def imageWeight (f : X → Y) (y : Y) : ℕ :=
  if ∃ x, f x = y then 1 else 0

@[simp] theorem image_at (f : X → Y) (x : X) : imageWeight f (f x) = 1 :=
  if_pos ⟨x,rfl⟩

theorem image_set (f : X → Y) (y : Y) : imageWeight f y ≤ 1 := by
  unfold imageWeight
  split <;> simp

theorem image_power (f : X → Y) (k : ℕ) (y : Y) :
    imageWeight f y ^ (k+1) = imageWeight f y := by
  unfold imageWeight
  split <;> simp

variable [Fintype Y]

theorem image_count_pos [Nonempty X] (f : X → Y) : 0 < count (imageWeight f) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨f x, Finset.mem_univ _, by simp⟩

variable [Fintype X] [AddCommGroup X]

def Stable (f : X → Y) : Prop := ∀ x y d, f (x+d) = f (y+d) ↔ f x = f y

omit [Fintype Y] in
theorem stable_mass {f : X → Y} (hf : Stable f) (x y : X) :
    (Law.uniform X).mass (Obs.read f) x = (Law.uniform X).mass (Obs.read f) y := by
  apply Finset.sum_equiv (Equiv.addRight (y - x)) (by simp)
  intro u _
  have he := hf x u (y-x)
  rw [add_sub_cancel] at he
  exact if_congr he.symm rfl rfl

theorem stable_image {f : X → Y} (hf : Stable f) (y : Y) :
    (push (Law.uniform X) f).w y =
      (imageWeight f y : ℝ) * (count (imageWeight f) : ℝ)⁻¹ := by
  let ν := Law.uniform X
  let c := ν.mass (Obs.read f) 0
  have he (z : Y) : (push ν f).w z = (imageWeight f z : ℝ) * c := by
    by_cases hz : ∃ x, f x = z
    · obtain ⟨x, rfl⟩ := hz
      rw [push_at, image_at, Nat.cast_one, one_mul]
      exact stable_mass hf x 0
    · have hn : ∀ x, f x ≠ z := not_exists.mp hz
      simp [imageWeight, push, pushW, hn]
  have ht := (push ν f).total
  simp only [he, ← Finset.sum_mul, ← Nat.cast_sum] at ht
  change (count (imageWeight f) : ℝ) * c = 1 at ht
  have hc : c = (count (imageWeight f) : ℝ)⁻¹ := by
    have hp : 0 < (count (imageWeight f) : ℝ) := Nat.cast_pos.mpr (image_count_pos f)
    calc
      c = (count (imageWeight f) : ℝ)⁻¹ * ((count (imageWeight f) : ℝ) * c) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      _ = _ := by rw [ht, mul_one]
  rw [← hc]
  exact he y

theorem stable_mass_count {f : X → Y} (hf : Stable f) (x : X) :
    (Law.uniform X).mass (Obs.read f) x = (count (imageWeight f) : ℝ)⁻¹ := by
  rw [← push_at (Law.uniform X) f x, stable_image hf, image_at, Nat.cast_one, one_mul]

theorem stable_entropy {f : X → Y} (hf : Stable f) :
    (Law.uniform X).H (Obs.read f) = Real.log (count (imageWeight f)) := by
  simp only [Law.H, stable_mass_count hf, Real.log_inv, neg_neg, ← Finset.sum_mul,
    Law.total, one_mul]

theorem stable_margin [Fintype Z] {f : X → Y} {p : Y → Z}
    (hf : Stable f) (hp : Stable (p ∘ f)) (x : X) :
    (margin p (imageWeight f) (p (f x)) : ℝ) =
      (count (imageWeight f) : ℝ) * (count (imageWeight (p ∘ f)) : ℝ)⁻¹ := by
  let g (y : Y) : ℝ := if p (f x) = p y then 1 else 0
  let ν := Law.uniform X
  have hnorm : 0 < (count (imageWeight f) : ℝ) := Nat.cast_pos.mpr (image_count_pos f)
  have he (y : Y) : (imageWeight f y : ℝ) =
      (count (imageWeight f) : ℝ) * (push ν f).w y := by
    rw [stable_image hf, ← div_eq_mul_inv, mul_div_cancel₀ _ hnorm.ne']
  calc
    _ = ∑ y, (imageWeight f y : ℝ) * g y := by
      rw [margin_cast]
      apply Finset.sum_congr rfl
      intro y _
      simp [g, eq_comm]
    _ = (count (imageWeight f) : ℝ) * ∑ y, pushW f ν.w y * g y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [he, mul_assoc]
      rfl
    _ = (count (imageWeight f) : ℝ) * ν.mass (Obs.read (p ∘ f)) x := by
      rw [push_integral]
      simp [Law.mass,g]
    _ = _ := by rw [stable_mass_count hp]

end Amplify.CQ
