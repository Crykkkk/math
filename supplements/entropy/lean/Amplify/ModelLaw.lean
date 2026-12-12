import Amplify.ModelView
import Amplify.Entropy

/-!
Independence of the two layer packets and of each prescribed mask from its
source frames. The independent targets form slots in which to place arbitrary
mask outputs while all donor slots are zero.
-/
noncomputable section
namespace Amplify.Model
open Classical Obs

theorem zero_mi {Ω : Type} [Fintype Ω] [AddCommGroup Ω] {a b : Obs Ω}
    (ha : Stable a) (hb : Stable b)
    (fill : ∀ y, ∃ d, rel a d y ∧ rel b d 0) :
    mi (Law.uniform Ω).H a b = 0 := by
  have flip : mi (Law.uniform Ω).H a b = mi (Law.uniform Ω).H b a := by
    rw [mi, mi, add_comm, sup_comm]
  rw [flip]
  apply Law.mi_uniform_eq_zero
  intro x y
  obtain ⟨d, hd, hz⟩ := fill (y-x)
  refine ⟨Equiv.addRight d, ?_, ?_⟩
  · intro u
    change rel b (u+d) u
    simpa only [add_comm d u, zero_add] using (hb d 0 u).mpr hz
  · intro u
    change rel a (u+d) y ↔ rel a u x
    have eq : rel a (x+d) y := by
      simpa only [add_comm d x, sub_add_cancel] using (ha d (y-x) x).mpr hd
    exact ⟨fun h => (ha u x d).mp (rel_trans h (rel_symm eq)),
      fun h => rel_trans ((ha u x d).mpr h) eq⟩

theorem fd {Ω : Type} {h : Obs Ω → ℝ} {a b : Obs Ω}
    (det : ∀ ⦃x y⦄, rel b x y → rel a x y) :
    condH h a b ≤ 0 := by
  rw [condH, sup_eq_right.mpr (le_def.mpr det), sub_self]

variable {Q A : Type} {τ : Tape Q A} {M : Machine Q A} {r : Guard Q A} {a : Act Q A}

abbrev H (τ : Tape Q A) := (Law.uniform (Sample τ)).H

@[simp] theorem D_zero (i : Bool) : D i (0 : Vec τ) = 0 := by
  simpa only [sub_self] using D_sub i (0 : Vec τ) 0
@[simp] theorem T_zero : T (0 : Pair τ) = 0 := by
  simpa only [sub_self] using T_sub (0 : Pair τ) 0
@[simp] theorem F_zero (r : Guard Q A) (a : Act Q A) (i : Bool) :
    F r a i (0 : Pair τ) = 0 := by
  simpa only [sub_self] using F_sub r a i (0 : Pair τ) 0

theorem frames_stable (M : Machine Q A) (z : Bool) : Stable (frames (U τ M z)) :=
  ((u_stable M z (.frame 0)).sup (u_stable M z (.frame 1))).sup
    (u_stable M z (.frame 2))

theorem layer_indep [Fintype Q] [Fintype A] :
    mi (H τ) (packet (U τ M false)) (packet (U τ M true)) ≤ 0 := by
  rw [packet_eq, packet_eq]
  apply le_of_eq
  apply zero_mi (frames_stable _ _) (frames_stable _ _)
  intro y
  refine ⟨fun z => if z then 0 else y false, ?_⟩
  simp only [rel_frames]
  exact ⟨rfl,rfl⟩

theorem frames_tc (z : Bool) : frameTC (H τ) (U τ M z) ≤ 0 := by
  let V := U τ M z
  have m1 : mi (H τ) (V (.frame 0)) (V (.frame 1)) = 0 := by
    apply zero_mi (u_stable _ _ _) (u_stable _ _ _)
    intro y
    refine ⟨fun t k => if k = 0 then y t k else 0, ?_⟩
    simp
  have m2 : mi (H τ) (V (.frame 0) ⊔ V (.frame 1)) (V (.frame 2)) = 0 := by
    apply zero_mi ((u_stable _ _ _).sup (u_stable _ _ _)) (u_stable _ _ _)
    intro y
    refine ⟨fun t k => if k = 2 then 0 else y t k, ?_⟩
    simp
  unfold mi at m1 m2
  change frameTC (H τ) V ≤ 0
  unfold frameTC frames
  linarith only [m1,m2]

theorem site_ok [Fintype Q] [Fintype A] (z : Bool) : SiteOK (H τ) 0 (U τ M z) := by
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
    BridgeOK (H τ) 0 (U τ M z) (U τ M (!z)) (E τ M z) i := by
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
    mi (H τ) (E τ M z (.t r c) ⊔ U τ M z (.w r c))
      (src (U τ M z) c ⊔ src (U τ M (!z)) c) ≤ 0 := by
  apply le_of_eq
  apply zero_mi ((e_stable _ _ _).sup (u_stable _ _ _))
    ((src_stable _ _ _).sup (src_stable _ _ _))
  intro y
  let f := fun t : Bool =>
    if t = z then localVal M (y z) (.w r c) else jointVal (y z) (y (!z)) (.t r c)
  refine ⟨targetOnly c f, ?_, ?_⟩
  · rw [rel_sup, rel_joint, rel_local]
    simp [localVal, jointVal, ha, f]
  · simp

theorem tail_mi (ha : M.action r = some a) (z : Bool) (c : Col) (i : Bool) :
    mi (H τ) (U τ M z (.p r c i)) (src (U τ M z) c) ≤ 0 := by
  apply le_of_eq
  apply zero_mi (u_stable _ _ _) (src_stable _ _ _)
  intro y
  refine ⟨targetOnly c (fun _ => localVal M (y z) (.p r c i)), ?_, ?_⟩
  · rw [rel_local]
    simp [localVal, ha]
  · simp

end Amplify.Model
