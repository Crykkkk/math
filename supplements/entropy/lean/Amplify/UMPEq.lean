import Amplify.ULaws
import Amplify.UMPView

/-! Readout agreement at a source guard and all masks. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
open Amplify.Rank.Tree (rel rel_sup)
variable {R : PartialRoutes τ} {r : I} {j : Fin (τ.rule r).l} {c : Column} {z i : Bool}
    {x y : R.Space K}

theorem rel_wval : rel (R.U K z (.w (port τ r c j))) x y ↔
    R.wVal r c j (x z) = R.wVal r c j (y z) := rel_site

theorem rel_pval : rel (R.U K z (.p (port τ r c j) i)) x y ↔
    R.pVal r c j i (x z) = R.pVal r c j i (y z) := rel_site

theorem rel_tval (hm : (τ.rule r).moving = true) : rel (R.E K z (.t (port τ r c j))) x y ↔
    R.tVal r c j (x z) (x (!z)) = R.tVal r c j (y z) (y (!z)) := by
  simp only [rel_edge,edgeVal,port,hm,if_true]

theorem rel_dval : rel (R.E K z (.d c i)) x y ↔
    R.dVal c i (x z) (x (!z)) = R.dVal c i (y z) (y (!z)) := rel_edge

theorem rel_w : rel (R.U K z (.w (port τ r c j))) x y ↔
    (x-y) z ((τ.rule r).pat.dst c j) = R.D (!(τ.rule r).dir) (R.T r j (R.donors r c ((x-y) z))) := by
  rw [rel_wval,← sub_eq_zero]
  change _ ↔ x z ((τ.rule r).pat.dst c j) - y z ((τ.rule r).pat.dst c j) =
    R.D _ (R.T r j (R.donors r c (x z - y z)))
  rw [wVal,wVal,sub_sub_sub_comm,sub_eq_zero,donors_sub,T_sub,D_sub]

theorem rel_p : rel (R.U K z (.p (port τ r c j) i)) x y ↔
    (x-y) z ((τ.rule r).pat.dst c j) = R.F r j i (R.donors r c ((x-y) z)) := by
  rw [rel_pval,← sub_eq_zero]
  change _ ↔ x z ((τ.rule r).pat.dst c j) - y z ((τ.rule r).pat.dst c j) =
    R.F r j i (R.donors r c (x z - y z))
  rw [pVal,pVal,sub_sub_sub_comm,sub_eq_zero,donors_sub,F_sub]

theorem rel_t (hm : (τ.rule r).moving = true) : rel (R.E K z (.t (port τ r c j))) x y ↔
    (x-y) (!z) ((τ.rule r).pat.dst c j) = R.T r j (R.donors r c ((x-y) z)) := by
  rw [rel_tval hm,← sub_eq_zero]
  change _ ↔ x (!z) ((τ.rule r).pat.dst c j) - y (!z) ((τ.rule r).pat.dst c j) =
    R.T r j (R.donors r c (x z - y z))
  rw [tVal,tVal,sub_sub_sub_comm,sub_eq_zero,donors_sub,T_sub]

theorem rel_sval : rel (R.U K z (.t (port τ r c j))) x y ↔
    R.tVal r c j (x z) (x z) = R.tVal r c j (y z) (y z) := rel_site

theorem rel_s : rel (R.U K z (.t (port τ r c j))) x y ↔
    (x-y) z ((τ.rule r).pat.dst c j) = R.T r j (R.donors r c ((x-y) z)) := by
  rw [rel_sval,← sub_eq_zero]
  change _ ↔ x z ((τ.rule r).pat.dst c j) - y z ((τ.rule r).pat.dst c j) =
    R.T r j (R.donors r c (x z - y z))
  rw [tVal,tVal,sub_sub_sub_comm,sub_eq_zero,donors_sub,T_sub]

theorem rel_d : rel (R.E K z (.d c i)) x y ↔ (x-y) (!z) c = R.D i ((x-y) z c) := by
  rw [rel_dval,← sub_eq_zero]
  change _ ↔ x (!z) c - y (!z) c = R.D i (x z c - y z c)
  rw [dVal,dVal,sub_sub_sub_comm,sub_eq_zero,D_sub]

@[simp] theorem rel_frames : rel (frames (R.U K z)) x y ↔ x z = y z := by
  simp only [frames,rel_all,rel_x,funext_iff]

@[simp] theorem rel_src :
    rel (src (R.U K z) r c) x y ↔ R.donors r c (x z) = R.donors r c (y z) := by
  simp only [src,rel_all,rel_x,funext_iff,donors]

theorem rel_srcD (h : rel (srcD (R.E K z) r c i) x y) :
    R.donors r c ((x-y) (!z)) = R.Ds r i (R.donors r c ((x-y) z)) :=
  funext fun b => rel_d.mp (rel_all.mp h b)

theorem rel_srcL (h : rel (srcL (R.U K z) r c i) x y) :
    ∀ b, R.Supported (R.side i) (R.donors r c ((x-y) z) b) :=
  fun b => rel_aux.mp (rel_all.mp h b)

theorem rel_srcR {d : Option A} (h : rel (srcR (R.U K z) r c i d) x y) :
    ∀ b, R.Supported (R.digit i d) (R.donors r c ((x-y) z) b) :=
  fun b => rel_digit.mp (rel_all.mp h b)

theorem rel_guard (h : rel (guard (R.U K z) r c) x y) :
    ∀ b, R.Supported (R.active r b) (R.donors r c ((x-y) z) b) := by
  intro b
  have e := (rel_sup _ _ _ _).mp (rel_all.mp h b)
  exact guard_support (r:=r) (u:=b) (rel_state.mp ((rel_sup _ _ _ _).mp e.1).1)
    (rel_digit.mp ((rel_sup _ _ _ _).mp e.1).2) (fun hb => rel_digit.mp (by simpa only [if_pos hb] using e.2))


theorem packet_eq [Fintype Q] [Fintype A] [Fintype I] :
    packet (R.U K z) = frames (R.U K z) := by
  apply le_antisymm
  · apply Rank.Tree.le_def.mpr
    intro x y h
    rw [packet,rel_all]
    rw [rel_frames] at h
    intro u
    rw [rel_site,h]
  · exact Finset.sup_le (fun c _ => le_sup (f:=R.U K z) (mem_univ (SiteKey.x (T:=τ) c)))


end Amplify.U.PartialRoutes

