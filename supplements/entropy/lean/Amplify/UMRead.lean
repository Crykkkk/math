import Amplify.UMLaws

/-! Conditional rank of each empty-stack readout. The three independent frame contributions are identical. -/
noncomputable section
namespace Amplify.U.Routes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
open Amplify.Rank.Tree (rel Row rel_sup le_def)
open Amplify.Rank (H)
open Module

theorem H_of_map {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {a : Row K V} (f : V →ₗ[K] W)
    (hs : Function.Surjective f) (eq : ∀ x y, rel a x y ↔ f x = f y) :
    H a = ↑(finrank K W) := by
  have h : a.dualCoannihilator = LinearMap.ker f := by
    ext x
    simpa [rel, LinearMap.mem_ker] using eq x 0
  have b := Subspace.finrank_add_finrank_dualCoannihilator_eq a
  rw [h] at b
  have c := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at c
  exact congrArg Nat.cast (Nat.add_right_cancel (b.trans c.symm))

variable (R : Routes τ)

def frameMap (K : Type) [Field K] (z : Bool) (c : Column) : R.Space K →ₗ[K] R.Vec K where
  toFun x := x z c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def outsideMap (K : Type) [Field K] (z : Bool) (c : Column) (s : Set R.Index) :
    R.Space K →ₗ[K] ({k // k ∉ s} → K) where
  toFun x := fun k => x z c k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem outside_surj (z : Bool) (c : Column) (s : Set R.Index) :
    Function.Surjective (R.outsideMap K z c s) := by
  intro y
  refine ⟨fun _ _ k => if h : k ∉ s then y ⟨k,h⟩ else 0, ?_⟩
  funext k
  exact dif_pos k.property

theorem H_frame (z : Bool) (c : Column) :
    H (R.U K z (.x c)) = ↑(Fintype.card R.Index) := by
  rw [H_of_map (R.frameMap K z c) (fun y => ⟨fun _ _ => y,rfl⟩) (fun _ _ => rel_x)]
  simp [Vec]

theorem frame_sum :
    frameSum H (R.values K) = 6 * ↑(Fintype.card R.Index) := by
  change ∑ _z : Bool, ∑ c, H (R.U K _z (.x c)) = _
  simp only [H_frame,sum_const,card_univ,Column,Col,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

def observed (q : Q) (z : Bool) (c : Column) (K : Type) [Field K] :=
    R.U K z (.state c q) ⊔ R.U K z (.digit c true none)

def missing (q : Q) := R.hidden (R.state q) ∩ R.hidden (R.digit true none)

theorem rel_observed (z : Bool) (c : Column) (q : Q) (x y : R.Space K) :
    rel (R.observed q z c K) x y ↔
    R.outsideMap K z c (R.missing q) x = R.outsideMap K z c (R.missing q) y := by
  rw [observed,rel_sup,rel_state,rel_digit]
  constructor
  · intro h
    funext k
    by_cases e : k.val ∈ R.hidden (R.state q)
    · exact sub_eq_zero.mp (h.2 _ (fun f => k.property ⟨e,f⟩))
    · exact sub_eq_zero.mp (h.1 _ e)
  · intro e
    exact ⟨fun k h => sub_eq_zero.mpr (congrFun e ⟨k,fun g => h g.1⟩),
      fun k h => sub_eq_zero.mpr (congrFun e ⟨k,fun g => h g.2⟩)⟩

theorem observed_le (z : Bool) (c : Column) (q : Q) :
    R.observed q z c K ≤ R.U K z (.x c) := by
  apply le_def.mpr
  intro x y h
  apply (R.rel_observed z c q x y).mpr
  funext k
  exact congrFun (rel_x.mp h) k.val

theorem count_missing (q : Q) :
    Fintype.card {k : R.Index // k ∈ R.missing q} = R.count q := by
  let f : {v // (R.loc v).q = q ∧ (R.loc v).stack true = []} →
      {k : R.Index // k ∈ R.missing q} :=
    fun v => ⟨⟨(v.val,.root),by simp [valid]⟩,
      ⟨rfl,v.property.1⟩,show ((R.loc v.val).stack true).head? = none from by simp [v.property.2]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      exact Subtype.ext (congrArg (fun k => k.val.val.1) he)
    · rintro ⟨⟨⟨v,s⟩,hs⟩,⟨⟨eq,st⟩,dig⟩⟩
      change s = .root at eq
      subst s
      exact ⟨⟨v,st,List.head?_eq_none_iff.mp dig⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem single_read (z : Bool) (c : Column) (q : Q) :
    condH H (R.U K z (.x c)) (R.observed q z c K) = ↑(R.count q) := by
  rw [condH, sup_eq_left.mpr (R.observed_le z c q), R.H_frame,
    H_of_map (R.outsideMap K z c (R.missing q)) (R.outside_surj _ _ _) (R.rel_observed _ _ _),
    finrank_pi, Fintype.card_subtype_compl]
  have n := Fintype.card_subtype_le (fun k => k ∈ R.missing q)
  rw [Nat.cast_sub n,R.count_missing]
  ring

theorem read_count (q : Q) :
    read H (R.values K) q = 3 * ↑(R.count q) := by
  change ∑ c, condH H (R.U K false (.x c)) (R.observed q false c K) = _
  simp only [single_read,sum_const,card_univ,Column,Col,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end Amplify.U.Routes

