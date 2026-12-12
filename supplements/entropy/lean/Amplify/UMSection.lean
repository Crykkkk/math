import Amplify.UMPNormalize
import Amplify.UMForward

/-! The compact feasible set and exact convex image for either closed source cone. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {J : Type}

variable {Q A I : Type} [Fintype Q] [Fintype A] [Fintype I]
set_option synthInstance.maxSize 2048

def sectionSet (T : Table Q A I) (S : Set (Profile (Key T))) (read : Option J → Q) (C : ℝ) :=
  {g ∈ S | eval (defect T) g = 0 ∧ eval (frameRow T) g ≤ C ∧ eval (readRow T (read none)) g = 1}

def output (T : Table Q A I) (read : Option J → Q) (g : Profile (Key T)) (j : J) :=
  eval (readRow T (read (some j))) g

variable (T : Table Q A I) (S : Set (Profile (Key T))) (read : Option J → Q) (C : ℝ)

theorem section_compact (closed : IsClosed S) (ha : S ⊆ admissible (Key T)) :
    IsCompact (sectionSet T S read C) := by
  have he : sectionSet T S read C =
      {g ∈ S | eval (defect T) g = 0 ∧ eval (frameRow T) g ≤ C} ∩
        {g | eval (readRow T (read none)) g = 1} := by
    ext g
    simp only [sectionSet,Set.mem_inter_iff,Set.mem_setOf_eq,and_assoc]
  rw [he]
  exact (capped_compact closed ha C).inter_right (isClosed_eq (continuous_eval _) continuous_const)

theorem section_convex {P : Set (Profile (Key T))} (hs : S = closedCone P) :
    Convex ℝ (sectionSet T S read C) := by
  subst S
  rintro x ⟨hx,dx,fx,mx⟩ y ⟨hy,dy,fy,my⟩ a b ha hb hab
  refine ⟨closedCone.add (closedCone.scale ha hx) (closedCone.scale hb hy),?_,?_,?_⟩
  · rw [eval_on_add,eval_on_smul,eval_on_smul,dx,dy,mul_zero,mul_zero,zero_add]
  · rw [eval_on_add,eval_on_smul,eval_on_smul]
    calc
      _ ≤ a*C + b*C := add_le_add (mul_le_mul_of_nonneg_left fx ha)
        (mul_le_mul_of_nonneg_left fy hb)
      _ = C := by rw [← add_mul,hab,one_mul]
  · rw [eval_on_add,eval_on_smul,eval_on_smul,mx,my,mul_one,mul_one,hab]

theorem output_convex {P : Set (Profile (Key T))} (hs : S = closedCone P) :
    Convex ℝ (output T read '' sectionSet T S read C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨_,section_convex T S read C hs hx hy ha hb hab,?_⟩
  funext j
  simp only [output,eval_on_add,eval_on_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem section_eq (D : Set (J → ℝ)) {P : Set (Profile (Key T))}
    (hs : S = closedCone P) (ha : S ⊆ admissible (Key T))
    (above : ∀ g ∈ S, eval (defect T) g = 0 → eval (readRow T (read none)) g = 1 →
      output T read g ∈ convexHull ℝ D)
    (below : ∀ x ∈ D, SectionLift T S read (fun i => i.elim 1 x) C) :
    IsCompact (sectionSet T S read C) ∧ output T read '' sectionSet T S read C = convexHull ℝ D := by
  refine ⟨section_compact T S read C (by rw [hs]; exact isClosed_closure) ha,
    Set.Subset.antisymm ?_ (convexHull_min ?_ (output_convex T S read C hs))⟩
  · rintro _ ⟨g,⟨m,z,_,one⟩,rfl⟩
    exact above g m z one
  · intro x hx
    obtain ⟨g,m,z,f,he⟩ := below x hx
    exact ⟨g,⟨m,z,f,he none⟩,funext (fun j => he (some j))⟩

end Amplify.U.Stream

