import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology

/-! Compactness of the finite convex hull of a compact set in finite dimension.
Carathéodory bounds the arity of the compact families of barycenters. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mixtures (P : Set E) (n : ℕ) : Set E :=
  (fun t : (Fin n → E) × (Fin n → ℝ) => ∑ i, t.2 i • t.1 i) ''
    ((Set.univ.pi (fun _ : Fin n => P)) ×ˢ stdSimplex ℝ (Fin n))

theorem mixtures_compact {P : Set E} (hp : IsCompact P) (n : ℕ) :
    IsCompact (mixtures P n) := by
  refine ((isCompact_univ_pi (fun _ => hp)).prod (isCompact_stdSimplex _)).image ?_
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp continuous_snd).smul
    ((continuous_apply i).comp continuous_fst)

theorem mixtures_mem {P : Set E} {n : ℕ} : mixtures P n ⊆ convexHull ℝ P := by
  rintro _ ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
  exact (convex_convexHull ℝ P).sum_mem (fun i _ => hw.1 i) hw.2
    (fun i _ => subset_convexHull ℝ P (hz i (Set.mem_univ _)))

variable [FiniteDimensional ℝ E]

theorem hull_eq_mixtures (P : Set E) :
    convexHull ℝ P = ⋃ n : Fin (finrank ℝ E + 2), mixtures P n.val := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun _ => mixtures_mem)
  intro x hx
  obtain ⟨ι,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hn := hi.card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  let e := (Fintype.equivFin ι).symm
  refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι,by omega⟩,(z ∘ e,w ∘ e),?_,?_⟩
  · exact ⟨fun j _ => hz ⟨e j,rfl⟩,fun j => (hw (e j)).le,(e.sum_comp w).trans hs⟩
  · exact (e.sum_comp (fun i => w i • z i)).trans he

theorem compact_convexHull {P : Set E} (hp : IsCompact P) : IsCompact (convexHull ℝ P) := by
  rw [hull_eq_mixtures P]
  exact isCompact_iUnion fun n => mixtures_compact hp n.val

end Amplify.U.Stream
