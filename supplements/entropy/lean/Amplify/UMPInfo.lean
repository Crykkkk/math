import Amplify.UMPEq

/-! Joint privacy of the rectangular mask tuples. At the targets we prescribe one independent frame per slot and site. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
open Amplify.Rank.Tree (rel rel_sup zero_mi)
open Amplify.Rank (H)
variable (R : PartialRoutes τ)
theorem layer_mi [Fintype Q] [Fintype A] [Fintype I] :
    mi H (packet (R.U K false)) (packet (R.U K true)) ≤ 0 := by
  rw [packet_eq,packet_eq]
  apply le_of_eq
  apply zero_mi
  intro y
  refine ⟨fun z => if z then 0 else y false,?_,?_⟩
  · rw [rel_frames]; rfl
  · rw [rel_frames]; rfl

theorem column_tc (z : Bool) (s : Finset Column) :
    tc H s (fun c => R.U K z (.x c)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [tc,Rank.shannon.empty]
  | insert c s hc ih =>
    have h : mi H (R.U K z (.x c)) (s.sup (fun d => R.U K z (.x d))) = 0 := by
      apply zero_mi
      intro y
      refine ⟨fun t k => if k = c then y t k else 0,?_,?_⟩
      · simp
      · have aux (u : Finset Column) (hu : c ∉ u) :
            rel (u.sup (fun d => R.U K z (.x d))) (fun t k => if k = c then y t k else 0) 0 := by
          clear hc ih
          induction u using Finset.induction_on with
          | empty => simp [rel]
          | insert d u hd ih =>
            have ne : d ≠ c := (ne_of_mem_of_not_mem (mem_insert_self _ _) hu)
            rw [sup_insert,rel_sup]
            exact ⟨rel_x.mpr (if_neg ne),ih (fun e => hu (mem_insert_of_mem e))⟩
        exact aux s hc
    rw [tc,Finset.sum_insert hc,Finset.sup_insert]
    rw [tc] at ih
    rw [mi] at h
    linarith only [ih,h]

theorem fill_frames (r : I) (c : Column) (f : Bool → Fin (τ.rule r).l → R.Vec K) :
    ∃ x : R.Space K, (∀ z, R.donors r c (x z) = 0) ∧
      ∀ z j, x z ((τ.rule r).pat.dst c j) = f z j := by
  let p := (τ.rule r).pat
  let x : R.Space K := fun s b =>
    if h : ∃ j, p.dst c j = b then f s h.choose else 0
  refine ⟨x,?_,?_⟩
  · intro z
    funext i
    have h : ¬ ∃ j, p.dst c j = p.src c i := fun ⟨j,e⟩ => p.separate c i j e.symm
    exact dif_neg h
  · intro z j
    have h : ∃ t, p.dst c t = p.dst c j := ⟨j,rfl⟩
    change x z (p.dst c j) = _
    rw [show x z (p.dst c j) = f z h.choose from dif_pos h,
      p.dst_inj c h.choose_spec]

theorem center_mi (z : Bool) (r : I) (c : Column) (hm : (τ.rule r).moving = true) :
    mi H (center (R.U K z) (R.E K z) r c) (src (R.U K z) r c ⊔ src (R.U K (!z)) r c) ≤ 0 := by
  apply le_of_eq
  apply zero_mi
  intro y
  obtain ⟨d,hs,hd⟩ := R.fill_frames r c (fun b j =>
    if b = z then R.wVal r c j (y z) else R.tVal r c j (y z) (y (!z)))
  refine ⟨d,?_,?_⟩
  · rw [center,rel_all]
    intro j
    rw [rel_sup,rel_tval hm]
    constructor
    · rw [tVal,hd,hs,T_zero,sub_zero,if_neg (Bool.not_ne_self _)]
    · split
      · rw [rel_wval,wVal,hd,hs,T_zero,D_zero,sub_zero,if_pos rfl]
      · simp [rel]
  · simp only [rel_sup,rel_src,hs]
    exact ⟨rfl,rfl⟩

theorem stay_mi (z : Bool) (r : I) (c : Column) :
    mi H (stay (R.U K z) r c) (src (R.U K z) r c) ≤ 0 := by
  apply le_of_eq
  apply zero_mi
  intro y
  obtain ⟨d,hs,hd⟩ := R.fill_frames r c (fun _ j => R.tVal r c j (y z) (y z))
  refine ⟨d,?_,?_⟩
  · rw [stay,rel_all]
    intro j
    rw [rel_sval,tVal,hd,hs,T_zero,sub_zero]
  · rw [rel_src,hs]; rfl

theorem masks_mi (z : Bool) (r : I) (c : Column) (i : Bool) :
    mi H (masks (R.U K z) r c i) (src (R.U K z) r c) ≤ 0 := by
  apply le_of_eq
  apply zero_mi
  intro y
  obtain ⟨d,hs,hd⟩ := R.fill_frames r c (fun _ j => R.pVal r c j i (y z))
  refine ⟨d,?_,?_⟩
  · rw [masks,rel_all]
    intro j
    rw [rel_pval,pVal,hd,hs,F_zero,sub_zero]
  · rw [rel_src,hs]; rfl

end Amplify.U.PartialRoutes

