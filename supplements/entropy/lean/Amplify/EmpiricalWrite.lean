import Amplify.EmpiricalCode
import Amplify.Sign
import Amplify.CQBase

/-! Reindex a finite outcome space and encode all needed observations
as a finite integer matrix. -/
noncomputable section
namespace Amplify.Empirical
open Classical

variable {Ω : Type} [Fintype Ω] {m : ℕ}
variable (e : Fin m ≃ Ω) (w : Ω → ℕ) (v : ℕ → Obs Ω)

def cls (i : ℕ) (x : Ω) : ℕ :=
  (Fintype.equivFin (Ω → Prop) (fun y => Obs.rel (v i) x y)).val

theorem cls_eq (i : ℕ) (x y : Ω) : cls v i x = cls v i y ↔ Obs.rel (v i) x y := by
  have a : Function.Injective (fun f => (Fintype.equivFin (Ω → Prop) f).val) :=
    Fin.val_injective.comp (Fintype.equivFin _).injective
  constructor
  · intro h
    have g := a h
    exact (congrFun g y).symm ▸ Obs.rfl_rel (v i) y
  · intro h
    show (fun f => (Fintype.equivFin (Ω → Prop) f).val) (fun z => Obs.rel (v i) x z) =
      (fun f => (Fintype.equivFin (Ω → Prop) f).val) (fun z => Obs.rel (v i) y z)
    exact congrArg (fun f => (Fintype.equivFin (Ω → Prop) f).val) (funext (fun z => propext (Obs.rel_left_iff h z)))

def write (d : ℕ) : TapeData :=
  (m,List.ofFn (fun x => w (e x)),List.ofFn (fun x => List.ofFn
    (fun i : Fin d => cls v i.val (e x))))

def weightsOf (t : TapeData) (x : Fin t.1) := weight t x.val
def varsOf (t : TapeData) (i : ℕ) := Obs.read (fun x : Fin t.1 => symbol t i x.val)

theorem weight_write (d : ℕ) (x : Fin m) :
    weightsOf (write e w v d) x = w (e x) := by
  simp [weightsOf,weight,write,List.getD_eq_getElem?_getD,x.isLt]

theorem symbol_write (d : ℕ) (x : Fin m) (i : ℕ) (hi : i < d) :
    symbol (write e w v d) i x.val = cls v i (e x) := by
  simp [symbol,write,List.getD_eq_getElem?_getD,x.isLt,hi]

theorem size_write (d : ℕ) : size (weightsOf (write e w v d)) = size w := by
  exact Fintype.sum_equiv e _ _ (weight_write e w v d)

theorem obs_write (d : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, i < d) (x y : Fin m) :
    Obs.rel (S.sup (varsOf (write e w v d))) x y ↔ Obs.rel (S.sup v) (e x) (e y) := by
  rw [CQ.rel_fin_sup,CQ.rel_fin_sup]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [varsOf,Obs.rel_read,symbol_write e w v d x i (h i hi),
    symbol_write e w v d y i (h i hi),cls_eq]

theorem ent_write (d : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, i < d)
    (hw : 0 < size w) (hx : 0 < size (weightsOf (write e w v d))) :
    (law _ hx).H (S.sup (varsOf (write e w v d))) = (law _ hw).H (S.sup v) := by
  have f (x : Fin m) :
      fiber (weightsOf (write e w v d)) (S.sup (varsOf (write e w v d))) x =
        fiber w (S.sup v) (e x) := by
    unfold fiber
    apply Fintype.sum_equiv e
    intro y
    rw [weight_write e w v d y,obs_write e w v d S h x y]
  unfold Law.H
  apply Fintype.sum_equiv e
  intro x
  rw [mass,mass,f x]
  simp only [law,weight_write e w v d x,size_write]

theorem part_write (d : ℕ) (l : List (List ℕ)) (h : ∀ s ∈ l, ∀ i ∈ s, i < d)
    (hw : 0 < size w) (hx : 0 < size (weightsOf (write e w v d))) :
    part (law _ hx).H (varsOf (write e w v d)) (l.map List.toFinset) =
      part (law _ hw).H v (l.map List.toFinset) := by
  unfold part
  congr 1
  apply List.map_congr_left
  intro S hS
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hS
  exact ent_write e w v d _ (fun i hi => h s hs i (List.mem_toFinset.mp hi)) hw hx

theorem exists_data (F : EncodedInequality) (h : ¬ F.Valid) :
    ∃ t : TapeData, ∃ hp : 0 < size (weightsOf t),
      score (law _ hp) (varsOf t) (F.2.1.map List.toFinset) (F.2.2.map List.toFinset) < 0 := by
  unfold EncodedInequality.Valid at h
  push Not at h
  obtain ⟨Ω,fin,μ,v,hs⟩ := h
  obtain ⟨w,hw,g⟩ := exists_counts μ v _ _ hs
  let d := ((F.2.1 ++ F.2.2).flatten.toFinset.sup id) + 1
  have bound (s : List ℕ) (hs : s ∈ F.2.1 ++ F.2.2) (i : ℕ) (hi : i ∈ s) : i < d :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=id) (List.mem_toFinset.mpr
      (List.mem_flatten.mpr ⟨s,hs,hi⟩)))
  let e := (Fintype.equivFin Ω).symm
  have hx : 0 < size (weightsOf (write e w v d)) := by rw [size_write]; exact hw
  refine ⟨write e w v d,hx,?_⟩
  rw [score,linval,part_write e w v d F.2.1
      (fun s hh => bound s (List.mem_append_left _ hh)) hw hx,
    part_write e w v d F.2.2 (fun s hh => bound s (List.mem_append_right _ hh)) hw hx]
  exact g

end Amplify.Empirical
