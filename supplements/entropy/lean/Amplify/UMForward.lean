import Amplify.UDomains
import Amplify.UMForwardMachine

/-! Streaming table semantics at zero defect on the full closed input cones. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {J : Type}

variable {Q A : Type} [Fintype Q] [Fintype A] [Fintype J]
set_option synthInstance.maxSize 2048

theorem upper (d : Dev Q A J) {g : Profile (Key (table d))}
    (m : g ∈ admissible _) (z : eval (defect (table d)) g = 0) :
    ∃ (M : Word J → ℝ) (Z : Word J → J → ℝ),
      Rec M Z ∧ (∀ w, d.accepts w → M w = 0) ∧
        M [] = eval (readRow (table d) (read d none)) g ∧
        ∀ j, Z [] j = eval (readRow (table d) (read d (some j))) g := by
  have h := (sound_of_admissible m).globalTrace
  rw [z] at h
  obtain ⟨p⟩ := h
  exact ⟨Forward.mass p,Forward.digits p,Forward.recurrence p,Forward.kill p,
    Forward.root p _,fun _ => Forward.root p _⟩

theorem upper_zero (d : Dev Q A J) {g : Profile (Key (table d))}
    (m : g ∈ admissible _) (z : eval (defect (table d)) g = 0)
    (mass0 : eval (readRow (table d) (read d none)) g = 0) :
    ∀ j, eval (readRow (table d) (read d (some j))) g = 0 := by
  obtain ⟨M,Z,h,_,hM,hZ⟩ := upper d m z
  exact fun j => (hZ j).symm.trans (congrFun (h.zero (hM.trans mass0)) j)

theorem upper_mem (d : Dev Q A J) {g : Profile (Key (table d))}
    (m : g ∈ admissible _) (z : eval (defect (table d)) g = 0)
    (mass1 : eval (readRow (table d) (read d none)) g = 1) :
    (fun j => eval (readRow (table d) (read d (some j))) g) ∈ convexHull ℝ (Body d.accepts) := by
  obtain ⟨M,Z,h,kill,hM,hZ⟩ := upper d m z
  rw [← funext hZ]
  exact h.upper kill (hM.trans mass1)

end Amplify.U.Stream

