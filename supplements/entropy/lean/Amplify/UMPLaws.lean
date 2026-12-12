import Amplify.UMPProbe

/-! All tests are exact except the two joint-decoder clauses, each bounded by the number of discarded source scalars for that instruction. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
open Amplify.Rank.Tree (rel rel_sup fd)
open Amplify.Rank (H)
variable (R : PartialRoutes τ) [Fintype I]

theorem full_fd {a b : Rank.Tree.Row K (R.Space K)}
    (h : ∀ ⦃x y⦄, rel b x y → rel a x y) : condH H a b ≤ ↑R.lost :=
  (fd h).trans (by positivity)

theorem site_law (z : Bool) : SiteLaw (bound H ↑R.lost) (R.U K z) := by
  refine ⟨(R.column_tc z _).le.trans (by positivity),?_,?_,?_,?_⟩
  · intro c q
    apply full_fd R
    intro x y h
    rw [rel_site,siteVal,siteVal,rel_x.mp h]
  · intro c i b
    apply full_fd R
    intro x y h
    rw [rel_site,siteVal,siteVal,rel_x.mp h]
  · intro c i
    apply full_fd R
    intro x y h
    rw [rel_site,siteVal,siteVal,rel_x.mp h]
  · intro c
    apply full_fd R
    intro x y h
    apply rel_digit.mpr
    apply support_iff.mpr
    intro v s hn
    apply outside (rel_state.mp h)
    rintro ⟨hs,hq⟩
    subst s
    exact hn (by simp [digit,R.entry v hq])

theorem bridge_law (z i : Bool) : BridgeLaw (bound H ↑R.lost) (R.U K z) (R.U K (!z)) (R.E K z) i := by
  constructor
  · intro c
    apply full_fd R
    intro x y h
    rw [rel_sup,rel_x,rel_x] at h
    rw [rel_dval,dVal,dVal,h.1,h.2]
  · intro c
    apply full_fd R
    intro x y h
    rw [rel_aux,rel_d.mp h]
    exact D_support _ _

theorem root_law (z : Bool) (r : I) (c : Column) :
    RootLaw (bound H ↑R.lost) (R.U K z) (R.U K (!z)) (R.E K z) (R.E K (!z)) r c := by
  intro hm
  refine ⟨(R.center_mi _ _ _ hm).trans (by positivity),?_,?_,?_⟩
  · apply full_fd R
    intro x y h
    rw [rel_sup,rel_frames,rel_frames] at h
    rw [center,rel_all]
    intro j
    rw [rel_sup,rel_tval hm,h.1,h.2]
    refine ⟨rfl,?_⟩
    split
    · rw [rel_wval,h.1]
    · simp [rel]
  · exact (R.moving_loss z r c hm).trans (by exact_mod_cast R.loss_le r)
  · intro j
    refine ⟨?_,?_,?_,?_⟩
    · apply full_fd R
      intro x y h
      rw [rel_sup,rel_t hm] at h
      rw [rel_state,h.2]
      exact T_state _ _
    · intro hp he
      apply full_fd R
      intro x y h
      rw [rel_sup,rel_t hm] at h
      rw [rel_digit,h.2]
      exact T_empty hp _ _ he
    · intro hp hn
      apply full_fd R
      intro x y h
      rw [rel_sup,rel_sup,rel_t hm] at h
      rw [rel_p,h.1.2,rel_srcD h.2]
      exact (F_pop_D hp (rel_guard h.1.1) j hn).symm
    · intro hb
      refine ⟨?_,?_,?_⟩
      · apply full_fd R
        intro x y h
        rw [rel_sup,rel_t hm] at h
        rw [rel_digit,h.2]
        exact T_write _ _ hb
      · apply full_fd R
        intro x y h
        rw [rel_sup,rel_t hm,rel_w] at h
        rw [rel_d,Bool.not_not,h.1,h.2]
      · apply full_fd R
        intro x y h
        rw [rel_sup,rel_w] at h
        rw [rel_digit,h.2]
        exact DT_keep _ _ hb

theorem push_law (z : Bool) (r : I) (c : Column) :
    PushLaw (bound H ↑R.lost) (R.U K z) (R.U K (!z)) (R.E K z) r c := by
  intro hb j
  apply full_fd R
  intro x y h
  rw [rel_sup,rel_sup,rel_sup,rel_w,rel_p] at h
  rw [rel_d,h.1.2,h.1.1.2,rel_srcD h.2]
  exact F_push_D (rel_guard h.1.1.1) j hb

theorem tail_law (z : Bool) (r : I) (c : Column) (i : Bool) :
    TailLaw (bound H ↑R.lost) (R.U K z) (R.U K (!z)) (R.E K z) r c i := by
  intro use
  refine ⟨(R.masks_mi _ _ _ _).trans (by positivity),?_,?_⟩
  · apply full_fd R
    intro x y h
    rw [rel_frames] at h
    rw [masks,rel_all]
    intro j
    rw [rel_pval,h]
  · intro j
    constructor
    · intro b
      apply full_fd R
      intro x y h
      rw [rel_sup,rel_sup,rel_p] at h
      rw [rel_digit,h.1.1]
      exact F_digit _ use (rel_srcR h.2)
    · apply full_fd R
      intro x y h
      rw [rel_sup,rel_sup,rel_sup,rel_p,rel_p] at h
      rw [rel_d,h.1.1.2,h.1.1.1,rel_srcD h.2]
      exact F_shift _ use (rel_srcL h.1.2)

theorem stationary_law (z : Bool) (r : I) (c : Column) :
    StayLaw (bound H ↑R.lost) (R.U K z) (R.U K (!z)) (R.E K z) r c := by
  intro hm
  refine ⟨(R.stay_mi _ _ _).trans (by positivity),?_,?_,?_⟩
  · apply full_fd R
    intro x y h
    rw [rel_frames] at h
    rw [stay,rel_all]
    intro j
    rw [rel_sval,h]
  · exact (R.stationary_loss z r c).trans (by exact_mod_cast R.loss_le r)
  · intro j
    refine ⟨?_,?_,?_⟩
    · apply full_fd R
      intro x y h
      rw [rel_sup,rel_s] at h
      rw [rel_state,h.2]
      exact T_state _ _
    · apply full_fd R
      intro x y h
      rw [rel_sup,rel_s] at h
      rw [rel_digit,h.2]
      exact T_stay _ _ hm
    · apply full_fd R
      intro x y h
      rw [rel_sup,rel_sup,rel_sup,rel_s,rel_p] at h
      rw [rel_d,h.1.2,h.1.1.2,rel_srcD h.2]
      exact F_stay_D (rel_guard h.1.1.1) j hm

theorem laws [Fintype Q] [Fintype A] : Laws (bound H ↑R.lost) (R.values K) where
  indep := R.layer_mi.trans (by positivity)
  packets z := by
    apply full_fd R
    intro x y h
    change rel (packet (R.U K z)) x y
    rw [packet_eq]
    exact h
  unused z i c j hm := by
    apply full_fd R
    intro x y _
    change rel (R.E K z (.t (port τ i c j))) x y
    simp only [rel_edge,edgeVal,port,hm, Bool.false_eq_true,if_false]
  single := R.site_law
  bridge := R.bridge_law
  root := R.root_law
  push := R.push_law
  stationary := R.stationary_law
  tail := R.tail_law

end Amplify.U.PartialRoutes

