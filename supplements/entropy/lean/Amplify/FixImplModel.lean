import Amplify.FixImplInfo

/-! All finite tests vanish on the routed binary model. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

open Obs
variable (R : Routes M a n)

theorem site_law (z : Bool) : SiteLaw R.cost (R.U z) := by
  refine ⟨(R.column_tc z _).le,?_,?_⟩
  · intro c q
    apply Model.fd
    intro x y h
    exact funext fun k => congrFun (rel_x.mp h) k.val
  · intro c i b
    apply Model.fd
    intro x y h
    exact funext fun k => congrFun (rel_x.mp h) k.val

theorem bridge_law (z i : Bool) : BridgeLaw R.cost (R.U z) (R.U (!z)) (R.E z) i := by
  constructor
  · intro c
    apply Model.fd
    intro x y h
    rw [rel_sup,rel_x,rel_x] at h
    rw [rel_dval,dVal,dVal,h.1,h.2]
  · intro c
    apply Model.fd
    intro x y h
    rw [rel_aux,rel_d.mp h]
    exact D_support _ _

theorem root_law (z : Bool) (r : Tag M) (c : Column) :
    RootLaw R.cost a (R.U z) (R.U (!z)) (R.E z) (R.E (!z)) r c := by
  refine ⟨R.center_mi _ _ _,?_,?_,?_⟩
  · apply Model.fd
    intro x y h
    rw [rel_sup,rel_frames,rel_frames] at h
    rw [center,rel_all]
    intro j
    rw [rel_sup,rel_tval,h.1,h.2]
    refine ⟨rfl,?_⟩
    split
    · rw [rel_wval,h.1]
    · simp
  · apply Model.fd
    intro x y h
    rw [rel_sup,rel_sup,route,dst,rel_all,rel_all] at h
    apply rel_src.mpr
    apply sub_eq_zero.mp
    change R.donors r c ((x-y) z) = 0
    apply T_inj (rel_guard h.1.1)
    intro j
    rw [← rel_t.mp (h.1.2 j)]
    exact sub_eq_zero.mpr (rel_x.mp (h.2 j))
  · intro j
    refine ⟨?_,?_,?_,?_⟩
    · apply Model.fd
      intro x y h
      rw [rel_sup,rel_t] at h
      rw [rel_state,h.2]
      exact T_state _ _
    · intro he
      apply Model.fd
      intro x y h
      rw [rel_sup,rel_t] at h
      rw [rel_digit,h.2]
      exact T_empty _ _ he
    · intro hn
      apply Model.fd
      intro x y h
      rw [rel_sup,rel_sup,rel_t] at h
      rw [rel_p,h.1.2,rel_srcD h.2]
      exact (F_pop_D (rel_guard h.1.1) j hn).symm
    · intro hb
      refine ⟨?_,?_,?_⟩
      · apply Model.fd
        intro x y h
        rw [rel_sup,rel_t] at h
        rw [rel_digit,h.2]
        exact T_write _ _ hb
      · apply Model.fd
        intro x y h
        rw [rel_sup,rel_t,rel_w] at h
        rw [rel_d,Bool.not_not,h.1,h.2]
      · apply Model.fd
        intro x y h
        rw [rel_sup,rel_w] at h
        rw [rel_digit,h.2]
        exact DT_keep _ _ hb

theorem push_law (z : Bool) (r : Tag M) (c : Column) :
    PushLaw R.cost a (R.U z) (R.U (!z)) (R.E z) r c := by
  intro hb j
  apply Model.fd
  intro x y h
  rw [rel_sup,rel_sup,rel_sup,rel_w,rel_p] at h
  rw [rel_d,h.1.2,h.1.1.2,rel_srcD h.2]
  exact F_push_D (rel_guard h.1.1.1) j hb

theorem tail_law (z : Bool) (r : Tag M) (c : Column) (i : Bool) :
    TailLaw R.cost (R.U z) (R.U (!z)) (R.E z) r c i := by
  intro use
  refine ⟨R.masks_mi _ _ _ _,?_,?_⟩
  · apply Model.fd
    intro x y h
    rw [rel_frames] at h
    rw [masks,rel_all]
    intro j
    rw [rel_pval,h]
  · intro j
    constructor
    · intro b
      apply Model.fd
      intro x y h
      rw [rel_sup,rel_sup,rel_p] at h
      rw [rel_digit,h.1.1]
      exact F_digit _ use (rel_srcR h.2)
    · apply Model.fd
      intro x y h
      rw [rel_sup,rel_sup,rel_sup,rel_p,rel_p] at h
      rw [rel_d,h.1.1.2,h.1.1.1,rel_srcD h.2]
      exact F_shift _ use (rel_srcL h.1.2)

theorem laws [Fintype Q] [Fintype A] : Laws R.cost a R.values where
  indep := R.layer_mi
  single := R.site_law
  bridge := R.bridge_law
  root := R.root_law
  push := R.push_law
  tail := R.tail_law

end Amplify.Fixed.Impl.Routes
