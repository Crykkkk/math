import Amplify.UImage
import Amplify.UMMatrix
import Amplify.UMSelect
import Amplify.UCRays

/-! The exact simultaneous image theorem. The signature of the source
is chosen before the enumerator of the desired rays. -/
noncomputable section
namespace Amplify.U
open Classical Select

namespace Select
variable {J K : Type} [Fintype K] [Fintype J] {D : List (Letter J) → Prop}
    {A : ℕ} {cost : Form K} {rows : Option (Option (Option J)) → Form K}

theorem chosen_image (ev : Evaluates (fun b => b) D A cost rows) (tag : Tagged D) (i : ℕ) :
    ∃ m : J → Form K, Represents (target D i) cost m := by
  obtain ⟨P,a,L,G,ok,retain⟩ := selector_auto A i tag
  obtain ⟨c,m,hc,hm⟩ := integer_out cost rows i P a L G
  have map : ∀ g, imageAt m g = c • out i P a L G (eval cost g) (imageAt rows g) := hm
  have lower : ∀ w, D w → word w (some none) = (mark i:ℝ) → ∀ S,
      Lift S cost rows (word w) → Lift S cost m (decode (word w)) := by
    rintro w hw eq S ⟨g,hg,z,b,hb,h⟩
    refine ⟨g,hg,z,c*b,mul_pos hc hb,?_⟩
    rw [map,z,h,show out i P a L G 0 (b • word w) = b • out i P a L G 0 (word w) by
      simpa only [mul_zero] using
        (out_smul (i:=i) (P:=P) (a:=a) (L:=L) (G:=G) b 0 (word w)),
      retain w hw eq,smul_smul]
  refine ⟨m,?_,?_,?_⟩
  · intro g hg
    obtain ⟨n,b,z⟩ := ev.upper g hg
    rw [map]
    exact .scale c hc.le (ok _ _ n b z)
  · rintro _ ⟨w,hw,eq,rfl⟩
    exact lower w hw eq _ (ev.binary w hw)
  · rintro _ ⟨w,hw,eq,rfl⟩ k _
    exact lower w hw eq _ (ev.ranks w hw k)

end Select

theorem representations (d : ℕ) :
    ∃ (K : Type) (_ : Fintype K) (cost : Form K),
      (∀ g ∈ admissible K, 0 ≤ eval cost g) ∧
      ∀ (P : RatCode d → Prop), REPred P →
        ∃ m : Fin d → Form K, Represents (ratVector '' {x | P x}) cost m := by
  obtain ⟨K,fk,A,cost,rows,ev,_,_⟩ :=
    lemma3 (fun b => b) (universalLanguage d) (universal_re d)
  refine ⟨K,fk,cost,fun g hg => (ev.upper g hg).1,?_⟩
  intro P re
  obtain ⟨i,e,ray⟩ := universal_rays P re
  obtain ⟨m,r⟩ := chosen_image ev (universal_tagged d) i
  refine ⟨m,r.retarget e ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ray x hx

/-- The matrix is integral, uses no side constraint, and the same matrix
works for entropy and every field. Each listed ray has a finite lift. -/
theorem exact_images (d : ℕ) :
    ∃ (K : Type) (_ : Fintype K) (cost : Form K),
      (∀ g ∈ admissible K, 0 ≤ eval cost g) ∧
      ∀ (P : RatCode d → Prop), REPred P → ∃ m : Fin d → Form K,
        imageAt m '' entropyCone K = {y | Hull (ratVector '' {x | P x}) y} ∧
        (∀ (k : Type) [Field k],
          imageAt m '' rankCone K k = {y | Hull (ratVector '' {x | P x}) y}) ∧
        ∀ x, P x → Lift (binaryRaw K) cost m (ratVector x) ∧
          ∀ (k : Type) [Field k], Lift (rankRaw K k) cost m (ratVector x) := by
  obtain ⟨K,fk,cost,nn,u⟩ := representations d
  refine ⟨K,fk,cost,nn,?_⟩
  intro P re
  obtain ⟨m,r⟩ := u P re
  exact ⟨m,r.entropy_image,r.rank_image,fun x hx => r.simultaneous.2.2 _ ⟨x,hx,rfl⟩⟩

end Amplify.U
