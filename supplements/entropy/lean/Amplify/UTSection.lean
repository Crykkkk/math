import Amplify.UTBad
import Amplify.UTFiber

/-! A single compact marked body, an effective negative description,
and the exact convex sections recovered by one supporting equality. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Select
variable {d : ℕ}

def indexed (d i : ℕ) := Body (denied d i)
def bank (d : ℕ) := Body (universalBad d)

theorem indexed_compact (d i : ℕ) : IsCompact (indexed d i) := Body.compact _
theorem bank_compact (d : ℕ) : IsCompact (bank d) := Body.compact _
theorem bank_unit {y} (h : y ∈ bank d) (j) : 0 ≤ y j ∧ y j ≤ 1 := Body.unit h j
theorem indexed_unit {i y} (h : y ∈ indexed d i) (j) : 0 ≤ y j ∧ y j ≤ 1 := Body.unit h j

theorem indexed_surjective {P : Set (Fin d → ℝ)} (hp : IsCompact P)
    (unit : ∀ x ∈ P, ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (re : REPred (fun w => Disjoint (cube w) P)) :
    ∃ i, indexed d i = P := by
  obtain ⟨i,e⟩ := denied_index _ re
  exact ⟨i,by rw [indexed,e,Body.eq_of_disjoint hp.isClosed unit]⟩

theorem indexed_body {D : List (Fin d → Bool) → Prop} (h : REPred D) :
    ∃ i, indexed d i = Body D := by
  obtain ⟨i,e⟩ := denied_index _ h
  exact ⟨i,congrArg Body e⟩

theorem bank_exposed {y} (h : y ∈ convexHull ℝ (bank d)) (i : ℕ) :
    0 ≤ tangent i y ∧ (tangent i y = 0 ↔
      y none = (mark i:ℝ) ∧ y (some none) = (mark i:ℝ)^2) :=
  ⟨(exposed (E:=denied d) h i).1,tangent_iff (E:=denied d) h i⟩

theorem bank_slice (d i : ℕ) :
    lower '' {y | y ∈ convexHull ℝ (bank d) ∧ tangent i y = 0} =
      convexHull ℝ (indexed d i) := fiber_hull (denied d) i

theorem bank_exact (d i : ℕ) (x : Fin d → ℝ) :
    attach i x ∈ convexHull ℝ (bank d) ↔ x ∈ convexHull ℝ (indexed d i) :=
  attach_hull_iff (E:=denied d)

variable {X : Type} {T : Set X} {f : X → Slots (Fin d) → ℝ}

theorem selected (e : f '' T = convexHull ℝ (bank d)) (i : ℕ) :
    (fun h => lower (f h)) '' {h | h ∈ T ∧ tangent i (f h) = 0} =
      convexHull ℝ (indexed d i) := by
  rw [← bank_slice,← e]
  ext x
  constructor
  · rintro ⟨h,⟨m,z⟩,rfl⟩
    exact ⟨f h,⟨⟨h,m,rfl⟩,z⟩,rfl⟩
  · rintro ⟨y,⟨⟨h,m,rfl⟩,z⟩,rfl⟩
    exact ⟨h,⟨m,z⟩,rfl⟩

theorem two_marks (e : f '' T = convexHull ℝ (bank d)) (i : ℕ) :
    (fun h => lower (f h)) '' {h | h ∈ T ∧
      f h none = (mark i:ℝ) ∧ f h (some none) = (mark i:ℝ)^2} =
      convexHull ℝ (indexed d i) := by
  rw [← selected e i]
  apply congrArg (Set.image _)
  ext h
  by_cases hm : h ∈ T
  · have p := bank_exposed (show f h ∈ convexHull ℝ (bank d) by rw [← e]; exact ⟨h,hm,rfl⟩) i
    simp only [Set.mem_setOf_eq,hm,true_and,p.2]
  · simp [hm]

theorem supporting (e : f '' T = convexHull ℝ (bank d)) (i : ℕ) {x} (h : x ∈ T) :
    0 ≤ tangent i (f x) ∧ (tangent i (f x) = 0 ↔
      f x none = (mark i:ℝ) ∧ f x (some none) = (mark i:ℝ)^2) :=
  bank_exposed (by rw [← e]; exact ⟨x,h,rfl⟩) i

end Amplify.U.Stream
