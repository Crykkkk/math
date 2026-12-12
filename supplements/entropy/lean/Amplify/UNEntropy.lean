import Amplify.UNInner

/-! Necessity for entropy, including the effective enumeration of actual
rational points whose conic hull is dense in the desired closed image. -/
noncomputable section
namespace Amplify.U
open Classical Finset Empirical CommonBit Select Filter Topology
variable {n d : ℕ}

namespace Grid

theorem contains_empirical (a : Finset (Fin n) → ℚ)
    {X : Type} [Fintype X] (w : X → ℕ) (hw : 0 < size w) (v : Fin n → Obs X) :
    profile (law w hw).H v ∈ closedCone (samples a) := by
  let v' := fun i : ℕ => if h : i < n then v ⟨i,h⟩ else ⊥
  let e := (Fintype.equivFin X).symm
  let t := write e w v' n
  have ht : 0 < size (weightsOf t) := by rw [size_write]; exact hw
  have eq : observation (n:=n) t ht = profile (law w hw).H v := by
    funext s
    have sub : ∀ i ∈ subset s, i < n := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.isLt
    rw [observation,ent_write e w v' n _ sub hw ht,subset,sup_image,
      show v' ∘ Fin.val = v from funext fun i => dif_pos i.isLt]
    rfl
  rw [← eq]
  exact contains _ _ a

theorem dense (a : Finset (Fin n) → ℚ) :
    entropyRaw (Fin n) ⊆ closedCone (samples a) := by
  rintro _ ⟨X,fx,μ,v,rfl⟩
  have lim : Tendsto (fun i => profile (approximation μ i).H v) atTop (𝓝 (profile μ.H v)) :=
    tendsto_pi_nhds.mpr fun s => entropies _ _
  apply isClosed_closure.mem_of_tendsto lim
  filter_upwards [pos_eventually μ] with i hi
  rw [approximation,dif_pos hi]
  exact contains_empirical _ _ hi _

theorem listed (a : Finset (Fin n) → ℚ) (m : Fin d → Form (Fin n)) :
    ∃ S, RationalCE S ∧ imageAt m '' samples a = realify '' S := by
  let M : Fin d → Finset (Fin n) → ℚ := fun i s => m i s
  let b := fun i => ∑ s, M i s * a s
  refine ⟨_,rationalCE_affine (ok_prim n) value_prim M b,?_⟩
  rw [samples,Set.image_image,Set.image_image]
  apply congrArg (fun f => f '' {x | ok x})
  funext u i
  simp [imageAt,eval,sample,realify,M,b,Rat.cast_sum,mul_add,sum_add_distrib,add_comm]

end Grid

theorem entropy_necessity (m : Fin d → Form (Fin n)) :
    ∃ S : Set (Fin d → ℚ), RationalCE S ∧
      closure (imageAt m '' entropyCone (Fin n)) = closedCone (realify '' S) := by
  obtain ⟨a,ha,_⟩ := CommonBit.simultaneous (Fin n)
  obtain ⟨S,ce,h⟩ := Grid.listed a m
  refine ⟨S,ce,?_⟩
  rw [entropy_generators (Grid.inside ha) (Grid.dense a) m,h]

end Amplify.U
