import Amplify.UTMarked

/-! A tangent to the parabola isolates one compact body after taking
finite convex combinations, including when that body is empty. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Select
variable {J : Type} {E : Programs J} {i : ℕ} {x : J → ℝ} {y : Slots J → ℝ}

def tangent (i : ℕ) (y : Slots J → ℝ) : ℝ :=
  y (some none) - 2 * (mark i:ℝ) * y none + (mark i:ℝ)^2

@[simp] theorem lower_attach (i : ℕ) (x : J → ℝ) : lower (attach i x) = x := rfl
@[simp] theorem tangent_attach (i : ℕ) (x : J → ℝ) : tangent i (attach i x) = 0 := by
  simp [tangent,attach]
  ring

theorem attach_mix (i : ℕ) (x y : J → ℝ) {a b : ℝ} (sum : a+b = 1) :
    attach i (a • x + b • y) = a • attach i x + b • attach i y := by
  funext j
  rcases j with _|(_|j)
  · simp only [attach,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← add_mul,sum,one_mul]
  · simp only [attach,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← add_mul,sum,one_mul]
  · rfl

theorem tangent_mix (i : ℕ) (x y : Slots J → ℝ) {a b : ℝ} (sum : a+b = 1) :
    tangent i (a • x + b • y) = a * tangent i x + b * tangent i y := by
  simp only [tangent,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination - ((mark i:ℝ)^2) * sum

theorem tangent_square (h : y ∈ Body (exclude E)) (i : ℕ) :
    tangent i y = (y none - (mark i:ℝ))^2 := by
  rw [tangent,Body.parabola h]
  ring

theorem attach_hull (h : x ∈ convexHull ℝ (Body (E i))) :
    attach i x ∈ convexHull ℝ (Body (exclude E)) := by
  let T := (attach i) ⁻¹' convexHull ℝ (Body (exclude E))
  have base : Body (E i) ⊆ T := fun _ e => subset_convexHull ℝ _ (attach_body e)
  have cv : Convex ℝ T := by
    intro u hu v hv a b ha hb sum
    change attach i (a • u + b • v) ∈ convexHull ℝ (Body (exclude E))
    rw [attach_mix i _ _ sum]
    exact convex_convexHull ℝ _ hu hv ha hb sum
  exact convexHull_min base cv h

theorem exposed (h : y ∈ convexHull ℝ (Body (exclude E))) (i : ℕ) :
    0 ≤ tangent i y ∧ (tangent i y = 0 →
      y none = (mark i:ℝ) ∧ y (some none) = (mark i:ℝ)^2 ∧
      lower y ∈ convexHull ℝ (Body (E i))) := by
  let T := {z : Slots J → ℝ | 0 ≤ tangent i z ∧ (tangent i z = 0 →
    z none = (mark i:ℝ) ∧ z (some none) = (mark i:ℝ)^2 ∧
    lower z ∈ convexHull ℝ (Body (E i)))}
  have base : Body (exclude E) ⊆ T := by
    intro z hz
    refine ⟨by rw [tangent_square hz]; exact sq_nonneg _,?_⟩
    intro e
    rw [tangent_square hz] at e
    have hz' : z none = (mark i:ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    exact ⟨hz',by rw [Body.parabola hz,hz'],subset_convexHull ℝ _ (Body.fiber hz hz')⟩
  have cv : Convex ℝ T := by
    intro u hu v hv a b ha hb sum
    rcases ha.eq_or_lt with rfl|pa
    · rw [zero_add] at sum
      simpa only [sum,zero_smul,one_smul,zero_add] using hv
    rcases hb.eq_or_lt with rfl|pb
    · rw [add_zero] at sum
      simpa only [sum,zero_smul,one_smul,add_zero] using hu
    have p := mul_nonneg ha hu.1
    have q := mul_nonneg hb hv.1
    refine ⟨by rw [tangent_mix i _ _ sum]; exact add_nonneg p q,?_⟩
    intro e
    rw [tangent_mix i _ _ sum] at e
    have eu := hu.2 (by
      exact (mul_eq_zero.mp (show a*tangent i u = 0 by linarith only [e,p,q])).resolve_left pa.ne')
    have ev := hv.2 (by
      exact (mul_eq_zero.mp (show b*tangent i v = 0 by linarith only [e,p,q])).resolve_left pb.ne')
    refine ⟨?_,?_,?_⟩
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eu.1,ev.1,← add_mul,sum,one_mul]
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eu.2.1,ev.2.1,← add_mul,sum,one_mul]
    · exact convex_convexHull ℝ _ eu.2.2 ev.2.2 ha hb sum
  exact convexHull_min base cv h

theorem tangent_iff (h : y ∈ convexHull ℝ (Body (exclude E))) (i : ℕ) :
    tangent i y = 0 ↔ y none = (mark i:ℝ) ∧ y (some none) = (mark i:ℝ)^2 := by
  constructor
  · intro e
    have p := (exposed h i).2 e
    exact ⟨p.1,p.2.1⟩
  · rintro ⟨p,q⟩
    rw [tangent,p,q]
    ring

theorem attach_hull_iff : attach i x ∈ convexHull ℝ (Body (exclude E)) ↔
    x ∈ convexHull ℝ (Body (E i)) :=
  ⟨fun h => ((exposed h i).2 (tangent_attach _ _)).2.2,attach_hull⟩

theorem fiber_hull (E : Programs J) (i : ℕ) :
    lower '' {y | y ∈ convexHull ℝ (Body (exclude E)) ∧ tangent i y = 0} =
    convexHull ℝ (Body (E i)) := by
  ext x
  constructor
  · rintro ⟨z,⟨h,e⟩,rfl⟩
    exact ((exposed h i).2 e).2.2
  · intro h
    exact ⟨attach i x,⟨attach_hull h,tangent_attach _ _⟩,rfl⟩

end Amplify.U.Stream
