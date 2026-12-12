import Amplify.UNEntropy
import Amplify.UTheorem4

/-! Closed-image classification. The matrix may have rational entries
in the necessity direction. Sufficiency uses an integer matrix. -/
noncomputable section
namespace Amplify.U
open Classical Select CommonBit
variable {K J : Type} [Fintype K] [Fintype J]
variable {n d : ℕ}

def qAt (m : J → QForm K) (x : Profile K) := fun j => QForm.value (m j) x

theorem rational_image {D : Set (Profile K)} (c : Cone D) (m : J → QForm K) :
    qAt m '' D = imageAt (QForm.integral m) '' D := by
  have pos : 0 < (QForm.common m : ℝ) := by exact_mod_cast QForm.common_pos m
  have eq : ∀ x, imageAt (QForm.integral m) x = (QForm.common m:ℝ) • qAt m x :=
    fun x => funext fun j => QForm.eval_integral m j x
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,c.scale (inv_pos.mpr pos).le hx,by rw [imageAt_smul,eq,inv_smul_smul₀ pos.ne']⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,c.scale pos.le hx,?_⟩
    funext j
    rw [eq]
    simp only [qAt,QForm.value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Generated (C : Set (Fin d → ℝ)) :=
  ∃ S : Set (Fin d → ℚ), RationalCE S ∧ C = closedCone (realify '' S)

def EntropyImage (C : Set (Fin d → ℝ)) :=
  ∃ (n : ℕ) (L : Fin d → QForm (Fin n)), C = closure (qAt L '' entropyCone (Fin n))

def RankImage (k : Type) [Field k] (C : Set (Fin d → ℝ)) :=
  ∃ (n : ℕ) (L : Fin d → QForm (Fin n)), C = closure (qAt L '' rankCone (Fin n) k)

def Simultaneous (n : ℕ) (C : Set (Fin d → ℝ)) :=
  ∃ m : MatrixRows n d, C = closure (matrixAt m '' entropyCone (Fin n)) ∧
    ∀ (k : Type) [Field k], C = closure (matrixAt m '' rankCone (Fin n) k)

theorem EntropyImage.generated {C : Set (Fin d → ℝ)} (h : EntropyImage C) : Generated C := by
  obtain ⟨n,L,rfl⟩ := h
  rw [rational_image (entropy _)]
  exact entropy_necessity _

def extendRows (m : MatrixRows n d) (j : Fin d) : Form (Fin n) :=
  fun s => if h : s = ∅ then 0 else m j ⟨s,h⟩

theorem extend_image {D : Set (Profile (Fin n))} (m : MatrixRows n d)
    (sub : D ⊆ admissible (Fin n)) :
    matrixAt m '' D = qAt (QForm.lift ∘ extendRows m) '' D := by
  have eq : trim (extendRows m) = m := by
    funext j s
    exact dif_neg s.property
  apply Set.EqOn.image_eq
  intro g hg
  have q := trim_eq (extendRows m) (sub hg)
  rw [eq] at q
  rw [q]
  exact funext fun j => (QForm.value_lift _ _).symm

theorem Simultaneous.entropyImage {C : Set (Fin d → ℝ)} (h : Simultaneous n C) :
    EntropyImage C := by
  obtain ⟨m,rfl,_⟩ := h
  exact ⟨n,_, congrArg closure (extend_image m (fun _ e => Or.inl e))⟩

theorem Simultaneous.rankImage {C : Set (Fin d → ℝ)} (h : Simultaneous n C)
    (k : Type) [Field k] : RankImage k C := by
  obtain ⟨m,_,r⟩ := h
  exact ⟨n,_,(r k).trans (congrArg closure (extend_image m (fun _ e =>
    Or.inr ⟨k,inferInstance,e⟩)))⟩

theorem generated_simultaneous (d : ℕ) :
    ∃ n, ∀ C : Set (Fin d → ℝ), Generated C → Simultaneous n C := by
  obtain ⟨n,h⟩ := closed_images d
  refine ⟨n,?_⟩
  rintro _ ⟨S,ce,rfl⟩
  obtain ⟨m,e,r⟩ := h S ce
  exact ⟨m,e.symm,fun k _ => (r k).symm⟩

theorem theorem1_entropy (d : ℕ) :
    ∃ n, ∀ C : Set (Fin d → ℝ),
      (Generated C ↔ EntropyImage C) ∧ (Generated C ↔ Simultaneous n C) := by
  obtain ⟨n,h⟩ := generated_simultaneous d
  exact ⟨n,fun C => ⟨⟨fun u => (h C u).entropyImage,EntropyImage.generated⟩,
    ⟨h C,fun v => v.entropyImage.generated⟩⟩⟩

end Amplify.U
