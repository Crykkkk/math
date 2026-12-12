import Amplify.UCHull

/-!
Ray-level strengthening. A single accepting word witnesses the lift of a
single generator, which avoids using closure or addition in a raw model.
-/
noncomputable section
namespace Amplify.U.Select
open Cert

variable {d : ℕ}

theorem universal_ray_at (i : ℕ) (x : RatCode d) (hx : accepts i x) :
    ∃ y : Fin d → ℝ, y ∈ target (universalLanguage d) i ∧
      ∃ c : ℝ, 0 < c ∧ y = c • ratVector x := by
  obtain ⟨w,hv⟩ := valid_exists i x
  exact ⟨decode (word w), ⟨w,⟨i,x,hv,hx⟩,(valid_marks hv).1,rfl⟩,
    factor x w.length, factor_pos x w.length,valid_decode hv⟩

theorem universal_ray_only {i : ℕ} {y : Fin d → ℝ}
    (h : y ∈ target (universalLanguage d) i) :
    ∃ x : RatCode d, accepts i x ∧ ∃ c : ℝ, 0 < c ∧ y = c • ratVector x := by
  obtain ⟨w,⟨n,x,hv,hx⟩,hw,rfl⟩ := h
  have e := mark_unique ((valid_marks hv).1.symm.trans hw)
  subst n
  exact ⟨x,hx,_,factor_pos x w.length,valid_decode hv⟩

theorem universal_rays (P : RatCode d → Prop) (h : REPred P) :
    ∃ i, Hull (target (universalLanguage d) i) = Hull (ratVector '' {x | P x}) ∧
      ∀ x, P x → ∃ y : Fin d → ℝ, y ∈ target (universalLanguage d) i ∧
        ∃ c : ℝ, 0 < c ∧ y = c • ratVector x := by
  obtain ⟨i,hi⟩ := Cert.index P h
  refine ⟨i,?_,fun x hx => universal_ray_at i x ((hi x).mpr hx)⟩
  rw [universal_hull_at, show accepts (d:=d) i = P from funext fun x => propext (hi x)]

end Amplify.U.Select
