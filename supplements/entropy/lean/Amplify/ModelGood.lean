import Amplify.ModelLaw

/-! Assemble all local equalities into the template's zero-defect property. -/
noncomputable section
namespace Amplify.Model
open Classical Obs
variable {Q A : Type} {τ : Tape Q A} {M : Machine Q A}
  {r : Guard Q A} {a : Act Q A}

theorem root_ok (hv : Live τ r a) (ha : M.action r = some a) (z : Bool) (c : Col) :
    RootOK (H τ) 0 (U τ M z) (U τ M (!z)) (E τ M z) (E τ M (!z)) r a c := by
  constructor
  · exact joint_mi ha z c
  · apply fd
    intro x y h
    rw [rel_sup, rel_frames, rel_frames] at h
    rw [rel_sup, rel_joint, rel_local, h.1, h.2]
    exact ⟨rfl,rfl⟩
  · apply fd
    intro x y h
    rw [rel_sup, rel_sup, rel_frame, rel_t] at h
    apply rel_src.mpr
    apply sub_eq_zero.mp
    apply T_inj hv (guard_ok h.1.1)
    rw [← h.2, h.1.2, sub_self]
  · apply fd
    intro x y h
    rw [rel_sup, rel_t] at h
    rw [rel_state, h.2]
    exact T_state hv (guard_ok h.1)
  · apply fd
    intro x y h
    rw [rel_sup, rel_t] at h
    rw [rel_digit, h.2]
    exact T_top hv (guard_ok h.1)
  · apply fd
    intro x y h
    rw [rel_sup, rel_w ha] at h
    rw [rel_digit, h.2]
    exact DT_top hv (guard_ok h.1)
  · apply fd
    intro x y h
    rw [rel_sup, rel_t, rel_w ha] at h
    rw [rel_d, Bool.not_not, h.1, h.2]
  · intro empty
    apply fd
    intro x y h
    rw [rel_sup, rel_t] at h
    rw [rel_digit, h.2]
    exact T_empty hv (guard_ok h.1) empty
  · intro nonempty
    apply fd
    intro x y h
    rw [rel_sup, rel_sup, rel_t] at h
    rw [rel_p ha, h.1.2, D_ok h.2]
    exact F_pop_shift hv (guard_ok h.1.1) nonempty

theorem push_ok (hv : Live τ r a) (ha : M.action r = some a) (z : Bool) (c : Col) :
    PushOK (H τ) 0 (U τ M z) (U τ M (!z)) (E τ M z) r a c := by
  apply fd
  intro x y h
  rw [rel_sup, rel_sup, rel_sup, rel_w ha, rel_p ha] at h
  rw [rel_d, h.1.2, h.1.1.2, D_ok h.2]
  exact (F_push_shift hv (guard_ok h.1.1.1)).symm

theorem tail_ok (hv : Live τ r a) (ha : M.action r = some a) (z : Bool) (c : Col) (i : Bool) :
    TailOK (H τ) 0 (U τ M z) (U τ M (!z)) (E τ M z) r c i := by
  constructor
  · exact tail_mi ha z c i
  · apply fd
    intro x y h
    rw [rel_frames] at h
    rw [rel_local, h]
  · intro b
    apply fd
    intro x y h
    rw [rel_sup, rel_sup, rel_p ha] at h
    rw [rel_digit, h.1.1]
    exact F_digit hv (R_ok h.2)
  · apply fd
    intro x y h
    rw [rel_sup, rel_sup, rel_sup, rel_p ha, rel_p ha] at h
    rw [rel_d, h.1.1.2, h.1.1.1, D_ok h.2]
    exact (F_shift hv (L_ok h.1.2)).symm

theorem good [Fintype Q] [Fintype A] {N : ℕ}
    (done : M.action (M.run N).guard = none) :
    Good M (model (tape M N) M) (H (tape M N)) 0 where
  indep := layer_indep
  single := site_ok
  bridge := bridge_ok
  root z _ _ c ha := root_ok (live_tape done ha) ha z c
  push z _ _ c ha := push_ok (live_tape done ha) ha z c
  tail z _ _ c i ha := tail_ok (live_tape done ha) ha z c i

end Amplify.Model
