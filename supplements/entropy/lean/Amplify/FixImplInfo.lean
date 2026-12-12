import Amplify.FixImplView

/-! Uniform privacy is proved jointly across destination slots. One
independent frame per destination is available at each site. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

open Obs
open Model (Stable)
variable (R : Routes M a n)
theorem ustable (z : Bool) (k : SiteKey M) : Stable (R.U z k) := by
  intro x y d
  cases k with
  | x c => simp
  | state c q => rw [rel_state,rel_state,add_sub_add_right_eq_sub]
  | digit c i b => rw [rel_digit,rel_digit,add_sub_add_right_eq_sub]
  | aux c i => rw [rel_aux,rel_aux,add_sub_add_right_eq_sub]
  | w p =>
    obtain ⟨r,c,j⟩ := p
    change rel (R.U z (.w (port r c j))) _ _ ↔ rel (R.U z (.w (port r c j))) x y
    rw [rel_w,rel_w,add_sub_add_right_eq_sub]
  | p p i =>
    obtain ⟨r,c,j⟩ := p
    change rel (R.U z (.p (port r c j) i)) _ _ ↔ rel (R.U z (.p (port r c j) i)) x y
    rw [rel_p,rel_p,add_sub_add_right_eq_sub]

theorem estable (z : Bool) (k : EdgeKey M) : Stable (R.E z k) := by
  intro x y d
  cases k with
  | d c i => rw [rel_d,rel_d,add_sub_add_right_eq_sub]
  | t p =>
    obtain ⟨r,c,j⟩ := p
    change rel (R.E z (.t (port r c j))) _ _ ↔ rel (R.E z (.t (port r c j))) x y
    rw [rel_t,rel_t,add_sub_add_right_eq_sub]

theorem stable (k : Key M) : Stable (R.values k) := by
  obtain ⟨z,u|e⟩ := k
  · exact R.ustable z u
  · exact R.estable z e

theorem sup_stable {I Ω : Type} [AddCommGroup Ω] (s : Finset I) {f : I → Obs Ω}
    (h : ∀ i, Stable (f i)) : Stable (s.sup f) := by
  intro x y d
  simp only [CQ.rel_fin_sup,h _ x y d]

theorem frame_stable (z : Bool) : Stable (frames (R.U z)) :=
  sup_stable _ (fun _ => R.ustable _ _)

theorem src_stable (z : Bool) (r : Tag M) (c : Column) : Stable (src (R.U z) r c) :=
  sup_stable _ (fun _ => R.ustable _ _)

theorem center_stable (z : Bool) (r : Tag M) (c : Column) :
    Stable (center (R.U z) (R.E z) r c) := by
  apply sup_stable
  intro j
  apply (R.estable _ _).sup
  split
  · exact R.ustable _ _
  · intro x y d; simp

theorem layer_mi [Fintype Q] [Fintype A] :
    mi R.H (packet (R.U false)) (packet (R.U true)) ≤ 0 := by
  rw [packet_eq,packet_eq]
  apply le_of_eq
  apply Model.zero_mi (R.frame_stable _) (R.frame_stable _)
  intro y
  refine ⟨fun z => if z then 0 else y false,?_⟩
  simp

theorem column_tc (z : Bool) (s : Finset Column) :
    tc R.H s (fun c => R.U z (.x c)) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have h : R.H ⊥ = 0 := (Law.uniform R.Space).shannon.empty
    simp [tc,h]
  | insert c s hc ih =>
    have h : mi R.H (R.U z (.x c)) (s.sup (fun d => R.U z (.x d))) = 0 := by
      apply Model.zero_mi (R.ustable _ _) (sup_stable _ (fun _ => R.ustable _ _))
      intro y
      refine ⟨fun t k => if k = c then y t k else 0,?_,?_⟩
      · simp
      · rw [CQ.rel_fin_sup]
        intro d hd
        have hne : d ≠ c := ne_of_mem_of_not_mem hd hc
        simp [hne]
    rw [tc,Finset.sum_insert hc,Finset.sup_insert]
    rw [tc] at ih
    rw [mi] at h
    linarith only [ih,h]

theorem fill_frames (r : Tag M) (c : Column) (f : Bool → Fin r.l → R.Vec) :
    ∃ x : R.Space, (∀ z, R.donors r c (x z) = 0) ∧
      ∀ z j, x z (r.pat.dst c j) = f z j := by
  obtain ⟨x,src,dst⟩ := Rect.fill r.pat c f
  exact ⟨x,fun z => congrFun src z,fun z j => congrFun (congrFun dst z) j⟩

theorem center_mi (z : Bool) (r : Tag M) (c : Column) :
    mi R.H (center (R.U z) (R.E z) r c) (src (R.U z) r c ⊔ src (R.U (!z)) r c) ≤ 0 := by
  apply le_of_eq
  apply Model.zero_mi (R.center_stable _ _ _) ((R.src_stable _ _ _).sup (R.src_stable _ _ _))
  intro y
  obtain ⟨d,hs,hd⟩ := R.fill_frames r c (fun b j =>
    if b = z then R.wVal r c j (y z) else R.tVal r c j (y z) (y (!z)))
  refine ⟨d,?_,?_⟩
  · rw [center,rel_all]
    intro j
    rw [rel_sup,rel_tval]
    constructor
    · rw [tVal,hd,hs,T_zero,sub_zero,if_neg (Bool.not_ne_self _)]
    · split
      · rw [rel_wval,wVal,hd,hs,T_zero,D_zero,sub_zero,if_pos rfl]
      · simp
  · simp only [rel_sup,rel_src,hs]
    exact ⟨rfl,rfl⟩

theorem masks_mi (z : Bool) (r : Tag M) (c : Column) (i : Bool) :
    mi R.H (masks (R.U z) r c i) (src (R.U z) r c) ≤ 0 := by
  apply le_of_eq
  apply Model.zero_mi (sup_stable _ (fun _ => R.ustable _ _)) (R.src_stable _ _ _)
  intro y
  obtain ⟨d,hs,hd⟩ := R.fill_frames r c (fun _ j => R.pVal r c j i (y z))
  refine ⟨d,?_,?_⟩
  · rw [rel_all]
    intro j
    rw [rel_pval,pVal,hd,hs,F_zero,sub_zero]
  · rw [rel_src,hs]; rfl

end Amplify.Fixed.Impl.Routes
