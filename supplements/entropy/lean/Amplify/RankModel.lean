import Amplify.RankView

/-! Disjointness of the masks and their donors and the rank witness. -/
noncomputable section
namespace Amplify.Rank.Tree
open Classical
variable {K Q A : Type} [Field K] {τ : Tape K Q A} {M : Machine Q A} {r : Guard Q A} {a : Act Q A}

@[simp] theorem D_zero (i : Bool) : D i (0 : Vec τ) = 0 := by
  simpa only [sub_self] using D_sub i (0 : Vec τ) 0
@[simp] theorem T_zero : T (0 : Pair τ) = 0 := by
  simpa only [sub_self] using T_sub (0 : Pair τ) 0
@[simp] theorem F_zero (r : Guard Q A) (a : Act Q A) (i : Bool) :
    F r a i (0 : Pair τ) = 0 := by
  simpa only [sub_self] using F_sub r a i (0 : Pair τ) 0

theorem layer_indep [Fintype Q] [Fintype A] :
    mi H (packet (U τ M false)) (packet (U τ M true)) ≤ 0 := by
  rw [packet_eq, packet_eq]
  apply le_of_eq
  apply zero_mi
  intro y
  refine ⟨fun z => if z then 0 else y false, ?_⟩
  simp only [rel_frames]
  exact ⟨rfl,rfl⟩

theorem frames_tc (z : Bool) : frameTC H (U τ M z) ≤ 0 := by
  let V := U τ M z
  have m1 : mi H (V (.frame 0)) (V (.frame 1)) = 0 := by
    apply zero_mi
    intro y
    refine ⟨fun t k => if k = 0 then y t k else 0, ?_⟩
    simp [V]
  have m2 : mi H (V (.frame 0) ⊔ V (.frame 1)) (V (.frame 2)) = 0 := by
    apply zero_mi
    intro y
    refine ⟨fun t k => if k = 2 then 0 else y t k, ?_⟩
    simp [V]
  unfold mi at m1 m2
  change frameTC H V ≤ 0
  unfold frameTC frames
  linarith only [m1,m2]

theorem site_ok [Fintype Q] [Fintype A] (z : Bool) : SiteOK H 0 (U τ M z) := by
  constructor
  · exact frames_tc _
  · rw [packet_eq]
    exact fd (fun {_ _} h => h)
  · intro j q
    apply fd
    intro x y h
    rw [rel_frame] at h
    rw [rel_local]
    simp [localVal, h]
  · intro j i a
    apply fd
    intro x y h
    rw [rel_frame] at h
    rw [rel_local]
    simp [localVal, h]
  · intro j i
    apply fd
    intro x y h
    rw [rel_frame] at h
    rw [rel_local]
    simp [localVal, h]

theorem bridge_ok (z i : Bool) :
    BridgeOK H 0 (U τ M z) (U τ M (!z)) (E τ M z) i := by
  constructor
  · intro j
    apply fd
    intro x y h
    rw [rel_sup, rel_frame, rel_frame] at h
    rw [rel_joint]
    simp [jointVal, h.1, h.2]
  · intro j
    apply fd
    intro x y h
    rw [rel_aux, rel_d.mp h]
    exact D_supported _ _

def targetOnly (c : Col) (f : Bool → Vec τ) : Sample τ :=
  fun z j => if j = c then f z else 0

@[simp] theorem target_val (c : Col) (f : Bool → Vec τ) (z : Bool) :
    targetOnly c f z c = f z := by simp [targetOnly]

@[simp] theorem target_donors (c : Col) (f : Bool → Vec τ) (z : Bool) :
    donors c (targetOnly c f z) = 0 := by
  funext j
  fin_cases c <;> cases j <;> simp [targetOnly, first, second]

theorem joint_mi (ha : M.action r = some a) (z : Bool) (c : Col) :
    mi H (E τ M z (.t r c) ⊔ U τ M z (.w r c))
      (src (U τ M z) c ⊔ src (U τ M (!z)) c) ≤ 0 := by
  apply le_of_eq
  apply zero_mi
  intro y
  let f := fun t : Bool =>
    if t = z then localVal M (y z) (.w r c) else jointVal (y z) (y (!z)) (.t r c)
  refine ⟨targetOnly c f, ?_, ?_⟩
  · rw [rel_sup, rel_joint, rel_local]
    simp [localVal, jointVal, ha, f]
  · simp

theorem tail_mi (ha : M.action r = some a) (z : Bool) (c : Col) (i : Bool) :
    mi H (U τ M z (.p r c i)) (src (U τ M z) c) ≤ 0 := by
  apply le_of_eq
  apply zero_mi
  intro y
  refine ⟨targetOnly c (fun _ => localVal M (y z) (.p r c i)), ?_, ?_⟩
  · rw [rel_local]
    simp [localVal, ha]
  · simp

end Amplify.Rank.Tree

/-! Assemble all local equalities into the template's zero-defect property. -/
noncomputable section
namespace Amplify.Rank.Tree
open Classical
variable {Q A K : Type} [Field K] {τ : Tape K Q A} {M : Machine Q A}
  {r : Guard Q A} {a : Act Q A}

theorem root_ok (hv : Live τ r a) (ha : M.action r = some a) (z : Bool) (c : Col) :
    RootOK H 0 (U τ M z) (U τ M (!z)) (E τ M z) (E τ M (!z)) r a c := by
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
    PushOK H 0 (U τ M z) (U τ M (!z)) (E τ M z) r a c := by
  apply fd
  intro x y h
  rw [rel_sup, rel_sup, rel_sup, rel_w ha, rel_p ha] at h
  rw [rel_d, h.1.2, h.1.1.2, D_ok h.2]
  exact (F_push_shift hv (guard_ok h.1.1.1)).symm

theorem tail_ok (hv : Live τ r a) (ha : M.action r = some a) (z : Bool) (c : Col) (i : Bool) :
    TailOK H 0 (U τ M z) (U τ M (!z)) (E τ M z) r c i := by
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
    Good M (model (tape K M N) M) H 0 where
  indep := layer_indep
  single := site_ok
  bridge := bridge_ok
  root z _ _ c ha := root_ok (live_tape done ha) ha z c
  push z _ _ c ha := push_ok (live_tape done ha) ha z c
  tail z _ _ c i ha := tail_ok (live_tape done ha) ha z c i

end Amplify.Rank.Tree

namespace Amplify.Rank.Tree
open Classical
variable {Q A K : Type} [Field K]

def bit (τ : Tape K Q A) : Vec τ :=
  build fun p s => if p = [] ∧ s = .root then 1 else 0

theorem bit_ne_zero (τ : Tape K Q A) : bit τ ≠ 0 := by
  intro h
  have e := congrArg (fun v => get v [] .root) h
  simp [bit, Tape.valid] at e

theorem bit_hidden {τ : Tape K Q A} {P : Path → Slot → Prop} (h : P [] .root) :
    Supports P (bit τ) := by
  intro p s n
  have ne : ¬ (p = [] ∧ s = .root) := by
    rintro ⟨rfl,rfl⟩
    exact n h
  simp [bit, ne]

theorem initial_pos (K : Type) [Field K] (M : Machine Q A) (N : ℕ) :
    0 < seed M (model (tape K M N) M) H := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro c _
  apply sub_pos.mpr
  apply Nat.cast_lt.mpr
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne le_sup_right ?_
  intro eq
  have e := sup_eq_right.mp eq.symm
  let τ := tape K M N
  let x : Sample τ := fun _ _ => bit τ
  have h : rel (test (U τ M false) M.start.guard c) x 0 := by
    simp only [test, rel_sup, rel_state, rel_digit, x, Pi.zero_apply, sub_zero]
    exact ⟨⟨bit_hidden ⟨rfl,rfl⟩, bit_hidden rfl⟩, bit_hidden rfl⟩
  exact bit_ne_zero τ (rel_frame.mp (le_def.mp e h))


end Amplify.Rank.Tree
