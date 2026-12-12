import Amplify.Base

/-! Finite entropy of observations. All laws, including those with null outcomes,
satisfy the Shannon inequalities. The strict order test uses full support. -/

noncomputable section
namespace Amplify

open Classical

namespace Obs
variable {Ω : Type}

@[simp] theorem rfl_rel (a : Obs Ω) (x : Ω) : rel a x x :=
  (OrderDual.ofDual a).iseqv.refl x

theorem rel_symm {a : Obs Ω} {x y : Ω} (h : rel a x y) : rel a y x :=
  (OrderDual.ofDual a).iseqv.symm h

theorem rel_trans {a : Obs Ω} {x y z : Ω} (h : rel a x y) (k : rel a y z) :
    rel a x z := (OrderDual.ofDual a).iseqv.trans h k

theorem rel_left_iff {a : Obs Ω} {x y : Ω} (h : rel a x y) (z : Ω) :
    rel a x z ↔ rel a y z := ⟨rel_trans (rel_symm h), rel_trans h⟩

end Obs

namespace Law
open Obs
variable {Ω : Type} [Fintype Ω] (μ : Law Ω)

theorem mass_eq_of_rel {a : Obs Ω} {x y : Ω} (h : rel a x y) :
    μ.mass a x = μ.mass a y := by
  unfold mass
  exact Finset.sum_congr rfl fun z _ => if_congr (rel_left_iff h z) rfl rfl

theorem w_le_mass (a : Obs Ω) (x : Ω) : μ.w x ≤ μ.mass a x := by
  let f := fun y => if rel a x y then μ.w y else 0
  have hf : ∀ y ∈ Finset.univ, 0 ≤ f y := by
    intro y _
    unfold f
    split
    · exact μ.nonneg _
    · exact le_rfl
  have hs := Finset.single_le_sum hf (Finset.mem_univ x)
  simpa only [f, rfl_rel, if_true, mass] using hs

theorem mass_nonneg (a : Obs Ω) (x : Ω) : 0 ≤ μ.mass a x :=
  (μ.nonneg x).trans (μ.w_le_mass a x)

theorem mass_pos_of_w_pos (a : Obs Ω) {x : Ω} (hx : 0 < μ.w x) :
    0 < μ.mass a x := hx.trans_le (μ.w_le_mass a x)

private theorem mass_term_antitone {a b : Obs Ω} (h : a ≤ b) (x y : Ω) :
    (if rel b x y then μ.w y else 0) ≤ (if rel a x y then μ.w y else 0) := by
  by_cases hxy : rel b x y
  · simp [hxy, le_def.mp h hxy]
  · simp only [if_neg hxy]
    split
    · exact μ.nonneg y
    · exact le_rfl

theorem mass_antitone {a b : Obs Ω} (h : a ≤ b) (x : Ω) :
    μ.mass b x ≤ μ.mass a x :=
  Finset.sum_le_sum fun y _ => μ.mass_term_antitone h x y

@[simp] theorem mass_bot (x : Ω) : μ.mass ⊥ x = 1 := by
  simp [mass, μ.total]

@[simp] theorem H_bot : μ.H ⊥ = 0 := by
  simp [H]

private theorem H_term_mono {a b : Obs Ω} (h : a ≤ b) (x : Ω) :
    μ.w x * (-Real.log (μ.mass a x)) ≤ μ.w x * (-Real.log (μ.mass b x)) := by
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log (μ.mass_pos_of_w_pos b hx)
      (μ.mass_antitone h x))) hx.le

theorem H_mono : Monotone μ.H := by
  intro a b h
  exact Finset.sum_le_sum fun x _ => μ.H_term_mono h x

theorem H_strictMono (hp : ∀ x, 0 < μ.w x) : StrictMono μ.H := by
  intro a b hab
  have hn := not_le_of_gt hab
  rw [le_def] at hn
  push Not at hn
  obtain ⟨x, y, ha, hb⟩ := hn
  have hm : μ.mass b x < μ.mass a x := by
    apply Finset.sum_lt_sum (fun z _ => μ.mass_term_antitone hab.le x z)
    exact ⟨y, Finset.mem_univ _, by simp only [if_neg hb, if_pos ha]; exact hp y⟩
  exact Finset.sum_lt_sum (fun z _ => μ.H_term_mono hab.le z)
    ⟨x, Finset.mem_univ _, mul_lt_mul_of_pos_left
      (neg_lt_neg (Real.log_lt_log (μ.mass_pos_of_w_pos b (hp x)) hm)) (hp x)⟩

theorem H_eq_zero_iff (hp : ∀ x, 0 < μ.w x) (a : Obs Ω) : μ.H a = 0 ↔ a = ⊥ := by
  constructor
  · intro h
    by_contra ne
    have hl := μ.H_strictMono hp (bot_lt_iff_ne_bot.mpr ne)
    rw [μ.H_bot, h] at hl
    exact lt_irrefl _ hl
  · rintro rfl
    exact μ.H_bot

theorem condH_pos (hp : ∀ x, 0 < μ.w x) (a b : Obs Ω) (h : ¬ a ≤ b) :
    0 < condH μ.H a b := by
  apply sub_pos.mpr
  apply μ.H_strictMono hp
  exact lt_of_le_not_ge le_sup_right (fun h' => h (le_sup_left.trans h'))

theorem uniform_w_pos [Nonempty Ω] (x : Ω) : 0 < (uniform Ω).w x := by
  unfold uniform
  simp only
  positivity

theorem condH_uniform_pos [Nonempty Ω] (a b : Obs Ω) (h : ¬ a ≤ b) :
    0 < condH (uniform Ω).H a b :=
  (uniform Ω).condH_pos uniform_w_pos a b h

/-- Independence follows by taking logarithms of the pointwise factorization. -/
theorem mi_eq_zero_of_mass (a b : Obs Ω)
    (hf : ∀ x, μ.mass (a ⊔ b) x = μ.mass a x * μ.mass b x) :
    mi μ.H a b = 0 := by
  unfold mi H
  rw [← Finset.sum_add_distrib, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [hf, Real.log_mul (μ.mass_pos_of_w_pos a hx).ne'
    (μ.mass_pos_of_w_pos b hx).ne']
  ring

/-- A symmetry moving one observation transitively while fixing the other
gives independence for uniform inputs. -/
theorem mi_uniform_eq_zero [Nonempty Ω] (a b : Obs Ω)
    (h : ∀ x y : Ω, ∃ e : Ω ≃ Ω, (∀ u, rel a (e u) u) ∧
      (∀ u, rel b (e u) y ↔ rel b u x)) :
    mi (uniform Ω).H a b = 0 := by
  let ν := uniform Ω
  have hb : ∀ x y, ν.mass b x = ν.mass b y := by
    intro x y
    obtain ⟨e, _, he⟩ := h x y
    apply Finset.sum_equiv e (by simp)
    intro u _
    have iff : rel b x u ↔ rel b y (e u) :=
      ⟨fun hu => rel_symm ((he u).mpr (rel_symm hu)),
       fun hu => rel_symm ((he u).mp (rel_symm hu))⟩
    exact if_congr iff rfl rfl
  apply ν.mi_eq_zero_of_mass
  intro x
  have hj (y : Ω) : ν.mass (a ⊔ b) x =
      ∑ u, if rel a x u ∧ rel b u y then ν.w u else 0 := by
    obtain ⟨e, ha, he⟩ := h x y
    apply Finset.sum_equiv e (by simp)
    intro u _
    apply if_congr _ rfl rfl
    simp only [rel_sup, he]
    exact ⟨fun ⟨au, bu⟩ => ⟨rel_trans au (rel_symm (ha u)), rel_symm bu⟩,
      fun ⟨au, bu⟩ => ⟨rel_trans au (ha u), rel_symm bu⟩⟩
  calc
    ν.mass (a ⊔ b) x = ∑ y, ν.w y * ν.mass (a ⊔ b) x := by
      rw [← Finset.sum_mul, ν.total, one_mul]
    _ = ∑ y, ∑ u, ν.w y * (if rel a x u ∧ rel b u y then ν.w u else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hj y, Finset.mul_sum]
    _ = ν.mass a x * ν.mass b x := by
      rw [Finset.sum_comm]
      change _ = (∑ u, if rel a x u then ν.w u else 0) * ν.mass b x
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [hb x u]
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases ha : rel a x u <;> by_cases hb' : rel b u y <;>
        simp [ha, hb', mul_comm]

/-- For two chosen classes the intersection is empty or a whole refined class.
It can carry at most one unit of normalized mass. -/
private theorem intersection_sum_le {a b r : Obs Ω} (hra : r ≤ a) (hrb : r ≤ b)
    (x y : Ω) :
    (∑ u, if rel a x u ∧ rel b y u then
      μ.w u * (μ.mass (a ⊔ b) u)⁻¹ else 0) ≤
    (if rel r x y then (1:ℝ) else 0) := by
  by_cases hc : ∃ z, rel a x z ∧ rel b y z
  · obtain ⟨z, ha, hb⟩ := hc
    have hr := rel_trans (le_def.mp hra ha) (rel_symm (le_def.mp hrb hb))
    rw [if_pos hr]
    calc
      _ = μ.mass (a ⊔ b) z * (μ.mass (a ⊔ b) z)⁻¹ := by
        nth_rw 1 [mass]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        have he : rel a x u ∧ rel b y u ↔ rel (a ⊔ b) z u :=
          and_congr (rel_left_iff ha _) (rel_left_iff hb _)
        rw [if_congr he rfl rfl]
        by_cases hu : rel (a ⊔ b) z u
        · rw [if_pos hu, if_pos hu, μ.mass_eq_of_rel hu]
        · rw [if_neg hu, if_neg hu, zero_mul]
      _ ≤ 1 := by
        by_cases hz : μ.mass (a ⊔ b) z = 0
        · simp [hz]
        · exact le_of_eq (mul_inv_cancel₀ hz)
  · have hz : ∀ u, ¬ (rel a x u ∧ rel b y u) := not_exists.mp hc
    simp only [hz, if_false, Finset.sum_const_zero]
    split <;> norm_num

private theorem mass_log_ratio_le {a b r : Obs Ω} (hra : r ≤ a) (hrb : r ≤ b) :
    (∑ u, μ.w u * (μ.mass a u * μ.mass b u /
      (μ.mass (a ⊔ b) u * μ.mass r u))) ≤ 1 := by
  let g (u x y : Ω) :=
    (if rel a x u ∧ rel b y u then μ.w u * (μ.mass (a ⊔ b) u)⁻¹ else 0) *
      (μ.w x * μ.w y * (μ.mass r x)⁻¹)
  have lift (u : Ω) :
      μ.w u * (μ.mass a u * μ.mass b u / (μ.mass (a ⊔ b) u * μ.mass r u)) =
      ∑ x, ∑ y, g u x y := by
    have ha : μ.mass a u = ∑ x, if rel a x u then μ.w x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact if_congr ⟨rel_symm,rel_symm⟩ rfl rfl
    have hb : μ.mass b u = ∑ y, if rel b y u then μ.w y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      exact if_congr ⟨rel_symm,rel_symm⟩ rfl rfl
    rw [ha, hb, div_eq_mul_inv, mul_inv]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    unfold g
    by_cases ha' : rel a x u
    · by_cases hb' : rel b y u
      · simp only [ha', hb', and_self, if_true, μ.mass_eq_of_rel (le_def.mp hra ha')]
        ring
      · simp [hb']
    · simp [ha']
  have bound (x y : Ω) :
      (∑ u, g u x y) ≤ (if rel r x y then μ.w y else 0) *
        (μ.w x * (μ.mass r x)⁻¹) := by
    unfold g
    rw [← Finset.sum_mul]
    have hn := mul_nonneg (mul_nonneg (μ.nonneg x) (μ.nonneg y))
      (inv_nonneg.mpr (μ.mass_nonneg r x))
    refine (mul_le_mul_of_nonneg_right (μ.intersection_sum_le hra hrb x y) hn).trans ?_
    split <;> exact le_of_eq (by ring)
  calc
    _ = ∑ x, ∑ y, ∑ u, g u x y := by
      simp only [lift]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ x, μ.w x := by
      apply Finset.sum_le_sum
      intro x _
      refine (Finset.sum_le_sum fun y _ => bound x y).trans ?_
      rw [← Finset.sum_mul]
      change μ.mass r x * (μ.w x * (μ.mass r x)⁻¹) ≤ μ.w x
      rcases (μ.nonneg x).eq_or_lt with hx | hx
      · simp [← hx]
      rw [← div_eq_mul_inv, mul_div_cancel₀ _ (μ.mass_pos_of_w_pos r hx).ne']
    _ = 1 := μ.total

/-- Conditional subadditivity obtained by applying log(t) ≤ t−1 on the support. -/
theorem entropy_subadd {a b r : Obs Ω} (hra : r ≤ a) (hrb : r ≤ b) :
    μ.H (a ⊔ b) + μ.H r ≤ μ.H a + μ.H b := by
  let t (u : Ω) := μ.mass a u * μ.mass b u / (μ.mass (a ⊔ b) u * μ.mass r u)
  have hv (u : Ω) :
      μ.w u * (-Real.log (μ.mass (a ⊔ b) u)) + μ.w u * (-Real.log (μ.mass r u)) -
        (μ.w u * (-Real.log (μ.mass a u)) + μ.w u * (-Real.log (μ.mass b u))) ≤
      μ.w u * t u - μ.w u := by
    rcases (μ.nonneg u).eq_or_lt with hu | hu
    · simp [← hu]
    have ha := μ.mass_pos_of_w_pos a hu
    have hb := μ.mass_pos_of_w_pos b hu
    have hj := μ.mass_pos_of_w_pos (a ⊔ b) hu
    have hr := μ.mass_pos_of_w_pos r hu
    have hp : 0 < t u := div_pos (mul_pos ha hb) (mul_pos hj hr)
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hu.le
    have he : Real.log (t u) =
        Real.log (μ.mass a u) + Real.log (μ.mass b u) -
        (Real.log (μ.mass (a ⊔ b) u) + Real.log (μ.mass r u)) := by
      unfold t
      rw [Real.log_div (mul_pos ha hb).ne' (mul_pos hj hr).ne',
          Real.log_mul ha.ne' hb.ne', Real.log_mul hj.ne' hr.ne']
    rw [he] at hl
    linarith only [hl]
  have ht : ∑ u, μ.w u * t u ≤ 1 := μ.mass_log_ratio_le hra hrb
  have hs := Finset.sum_le_sum (s := Finset.univ) fun u _ => hv u
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, μ.total] at hs
  unfold H
  linarith only [hs, ht]

theorem shannon : Shannon μ.H where
  empty := μ.H_bot
  mono := μ.H_mono
  submod x y z := by
    have h := μ.entropy_subadd (a := x ⊔ z) (b := y ⊔ z) (r := z)
      le_sup_right le_sup_right
    rw [show x ⊔ z ⊔ (y ⊔ z) = x ⊔ y ⊔ z by
      simp only [sup_left_comm, sup_comm, sup_idem]] at h
    exact h

end Law
end Amplify
