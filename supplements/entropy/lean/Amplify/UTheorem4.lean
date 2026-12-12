import Amplify.URelabel
import Amplify.UExact
import Amplify.UCRational

/-! Literal matrix formulation of the exact image theorem for subsets
of rational vector space given by a computable enumeration. -/
noncomputable section
namespace Amplify.U
open Classical Select

theorem fixed_representations (d : ℕ) :
    ∃ (n : ℕ) (cost : Form (Fin n)),
      (∀ g ∈ admissible (Fin n), 0 ≤ eval cost g) ∧
      ∀ S : Set (Fin d → ℚ), RationalCE S →
        ∃ m : Fin d → Form (Fin n), Represents (realify '' S) cost m := by
  obtain ⟨K,fk,A,cost,rows,ev,_,_⟩ :=
    lemma3 (fun b => b) (universalLanguage d) (universal_re d)
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K,Rename.row e cost,?_,?_⟩
  · intro g hg
    rw [Rename.eval_swap]
    exact (ev.upper _ (Rename.admiss e.symm hg)).1
  intro S re
  obtain ⟨i,h,ray⟩ := universal_rational_rays S re
  obtain ⟨m,r⟩ := chosen_image ev (universal_tagged d) i
  refine ⟨_, Rename.represents e (r.retarget h ?_)⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ray _ hq

variable {d n : ℕ}
def Witness (P : Set (Profile (Fin n))) (m : MatrixRows n d) (x : Fin d → ℝ) : Prop :=
  ∃ g ∈ P, ∃ c : ℝ, 0 < c ∧ matrixAt m g = c • x

theorem Lift.witness {cost : Form (Fin n)} {m : Fin d → Form (Fin n)}
    {x : Fin d → ℝ} {P : Set (Profile (Fin n))}
    (l : Lift P cost m x) (sub : P ⊆ admissible (Fin n)) : Witness P (trim m) x := by
  obtain ⟨g,hg,_,c,hc,e⟩ := l
  exact ⟨g,hg,c,hc,(trim_eq _ (sub hg)).trans e⟩

theorem trim_image {P : Set (Profile (Fin n))} (m : Fin d → Form (Fin n))
    (sub : P ⊆ admissible (Fin n)) : matrixAt (trim m) '' P = imageAt m '' P :=
  Set.EqOn.image_eq (fun _ hx => trim_eq m (sub hx))

/-- Theorem 4. n is fixed before S is specified. The image consists of
exactly finite positive combinations, including zero, without any closure
on the right. The matrix has precisely 2^n−1 columns (see columns). -/
theorem theorem4 (d : ℕ) :
    ∃ n : ℕ, ∀ S : Set (Fin d → ℚ), RationalCE S → ∃ m : MatrixRows n d,
      matrixAt m '' entropyCone (Fin n) = {y | Hull (realify '' S) y} ∧
      (∀ (k : Type) [Field k],
        matrixAt m '' rankCone (Fin n) k = {y | Hull (realify '' S) y}) ∧
      ∀ x ∈ S, Witness (binaryRaw (Fin n)) m (realify x) ∧
        ∀ (k : Type) [Field k], Witness (rankRaw (Fin n) k) m (realify x) := by
  obtain ⟨n,cost,_,u⟩ := fixed_representations d
  refine ⟨n,?_⟩
  intro S re
  obtain ⟨m,r⟩ := u S re
  refine ⟨trim m,?_,?_,?_⟩
  · exact (trim_image m (fun _ h => Or.inl h)).trans r.entropy_image
  · intro k f
    exact (trim_image m (fun _ h => Or.inr ⟨k,f,h⟩)).trans (r.rank_image k)
  · intro x hx
    obtain ⟨b,t⟩ := r.simultaneous.2.2 _ ⟨x,hx,rfl⟩
    refine ⟨b.witness (fun _ h => Or.inl (closedCone.basic (binary_entropy h))),?_⟩
    intro k f
    exact (t k).witness fun _ h => Or.inr ⟨k,f,closedCone.basic h⟩

theorem closed_images (d : ℕ) :
    ∃ n : ℕ, ∀ S : Set (Fin d → ℚ), RationalCE S → ∃ m : MatrixRows n d,
      closure (matrixAt m '' entropyCone (Fin n)) = closedCone (realify '' S) ∧
      ∀ (k : Type) [Field k],
        closure (matrixAt m '' rankCone (Fin n) k) = closedCone (realify '' S) := by
  obtain ⟨n,u⟩ := theorem4 d
  refine ⟨n,?_⟩
  intro S re
  obtain ⟨m,e,r,_⟩ := u S re
  exact ⟨m,congrArg closure e,fun k _ => congrArg closure (r k)⟩

end Amplify.U
