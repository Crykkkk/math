import Amplify.UMPInfo

/-! Only the joint decoder needs extra information. One scalar for each discarded source suffices to recover the entire guarded source tuple. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]

open Amplify.Rank.Tree (Row rel rel_sup fd)
open Amplify.Rank (H)
open Module

theorem fd_with_probe {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {a b : Row K V} (f : V →ₗ[K] W)
    (det : ∀ ⦃x y⦄, rel b x y → f (x-y) = 0 → rel a x y) :
    condH H a b ≤ ↑(finrank K W) := by
  let u : Row K V := (LinearMap.ker f).dualAnnihilator
  have hd : condH H a (u ⊔ b) ≤ 0 := by
    apply fd
    intro x y h
    rw [rel_sup] at h
    apply det h.2
    have e := h.1
    unfold u at e
    rwa [rel,Subspace.dualAnnihilator_dualCoannihilator_eq,LinearMap.mem_ker] at e
  have hu : H u ≤ ↑(finrank K W) := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq u
    rw [show u.dualCoannihilator = LinearMap.ker f from
      Subspace.dualAnnihilator_dualCoannihilator_eq] at h
    have he := Nat.add_right_cancel (h.trans f.finrank_range_add_finrank_ker.symm)
    rw [H,he]
    exact_mod_cast Submodule.finrank_le (LinearMap.range f)
  exact (Rank.shannon.via a u b).trans (by linarith [Rank.shannon.cond_le u b])

variable (R : PartialRoutes τ)

def probe (K : Type) [Field K] (z : Bool) (r : I) (c : Column) :
    R.Space K →ₗ[K] (R.Missing r → K) where
  toFun x p := R.donors r c (x z) p.val.1 ⟨(p.val.2,.root),by simp [valid]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recover {z : Bool} {r : I} {c : Column} {x y : R.Space K}
    (hg : rel (guard (R.U K z) r c) x y)
    (hm : R.probe K z r c (x-y) = 0)
    (hz : ∀ j, R.T r j (R.donors r c ((x-y) z)) = 0) :
    rel (src (R.U K z) r c) x y := by
  apply rel_src.mpr
  apply sub_eq_zero.mp
  change R.donors r c ((x-y) z) = 0
  refine T_inj (rel_guard hg) (fun p => ?_) hz
  rw [get, dif_pos (by simp [valid])]
  exact congrFun hm p

theorem moving_loss (z : Bool) (r : I) (c : Column) (hm : (τ.rule r).moving = true) :
    condH H (src (R.U K z) r c)
      (guard (R.U K z) r c ⊔ route (R.E K z) r c ⊔ dst (R.U K (!z)) r c) ≤ ↑(R.loss r) := by
  rw [loss,← finrank_pi (R:=K)]
  apply fd_with_probe (R.probe K z r c)
  intro x y h hp
  rw [rel_sup,rel_sup,route,dst,rel_all,rel_all] at h
  apply recover R h.1.1 hp
  intro j
  rw [← (rel_t hm).mp (h.1.2 j)]
  exact sub_eq_zero.mpr (rel_x.mp (h.2 j))

theorem stationary_loss (z : Bool) (r : I) (c : Column) :
    condH H (src (R.U K z) r c)
      (guard (R.U K z) r c ⊔ stay (R.U K z) r c ⊔ dst (R.U K z) r c) ≤ ↑(R.loss r) := by
  rw [loss,← finrank_pi (R:=K)]
  apply fd_with_probe (R.probe K z r c)
  intro x y h hp
  rw [rel_sup,rel_sup,stay,dst,rel_all,rel_all] at h
  apply recover R h.1.1 hp
  intro j
  rw [← rel_s.mp (h.1.2 j)]
  exact sub_eq_zero.mpr (rel_x.mp (h.2 j))

end Amplify.U.PartialRoutes

