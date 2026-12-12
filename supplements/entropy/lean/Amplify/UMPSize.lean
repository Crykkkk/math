import Amplify.UMPVec

/-! Frame dimension is one root plus the total stack length at each vertex. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]

variable (R : PartialRoutes τ)

def atRoot (v : R.V) : Finset (R.V × Slot) :=
  insert (v,.root) (univ.biUnion fun i : Bool =>
    (range ((R.loc v).stack i).length).image fun d => (v,.tail i d))

theorem first_eq {v : R.V} {k : R.V × Slot} (h : k ∈ R.atRoot v) : k.1 = v := by
  simp only [atRoot,mem_insert,mem_biUnion,mem_image] at h
  rcases h with rfl|⟨i,_,d,_,rfl⟩ <;> rfl

theorem card_atRoot (v : R.V) : (R.atRoot v).card = R.weight v := by
  unfold atRoot
  rw [card_insert_of_notMem (by simp),card_biUnion]
  · have h (i : Bool) :
        ((range ((R.loc v).stack i).length).image fun d => (v,Slot.tail i d)).card =
          ((R.loc v).stack i).length := by
      rw [card_image_of_injective _ (by intro i j e; simpa using e),card_range]
    simp only [h,weight,Fintype.sum_bool]
    omega
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro k hk hl
    obtain ⟨d,_,rfl⟩ := mem_image.mp hk
    obtain ⟨e,_,hg⟩ := mem_image.mp hl
    exact hij (by cases hg; rfl)

theorem card_index : Fintype.card R.Index = ∑ v, R.weight v := by
  change Fintype.card ↥(univ.biUnion R.atRoot) = _
  rw [Fintype.card_coe,card_biUnion]
  · exact sum_congr rfl (fun v _ => R.card_atRoot v)
  · intro v _ w _ h
    exact disjoint_left.mpr (fun _ hv hw => h ((R.first_eq hv).symm.trans (R.first_eq hw)))

end Amplify.U.PartialRoutes

