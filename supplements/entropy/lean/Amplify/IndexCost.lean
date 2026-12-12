import Amplify.IndexLiftBound

/-! The cost groups and their exact fractional multiplier. All entropy
charges here are derived from per-vertex decoding bounds. -/
noncomputable section
namespace Amplify.Index
open Classical

variable {I J L : Type} [Fintype I] [Fintype J] {k : ℕ}

structure Costs (I J : Type) [Fintype J] (k : ℕ) where
  given : J → Finset I
  want : J → Finset I
  sep : ∀ j i, i ∈ want j → i ∉ given j
  bal : ∀ i, (Finset.univ.filter (fun j => i ∈ want j)).card = k+1

abbrev Slot (k : ℕ) := Fin (k+2)
abbrev Fill (J : Type) (k : ℕ) := J × Slot k
abbrev Original (I J : Type) (k : ℕ) := I ⊕ Fill J k

namespace Costs
variable (C : Costs I J k)

def first (i : I) : ↥(Finset.univ.filter fun j => i ∈ C.want j) ≃ Fin (k+1) :=
  Finset.equivFinOfCardEq (C.bal i)

def skip (a : Slot k) : ↥(Finset.univ.erase a) ≃ Fin (k+1) :=
  Finset.equivFinOfCardEq (by simp [Finset.card_erase_of_mem,Slot])

def channel (j : J) (a : Slot k) : Finset (Original I J k ⊕ Fill J k) :=
  insert (.inr (j,a)) ((C.given j).image fun i => .inl (.inl i))

def routes : Lift.Demand (Original I J k) (Fill J k) k
  | .inl i, n => C.channel ((C.first i).symm n).val 0
  | .inr (j,a), n => C.channel j ((skip a).symm n).val

omit [Fintype I] in
theorem no_self (r : Original I J k) (i : Fin (k+1)) : .inl r ∉ C.routes r i := by
  rcases r with x | ⟨j,a⟩
  · have u := ((C.first x).symm i).property
    have g := C.sep _ _ (Finset.mem_filter.mp u).2
    simp [routes, channel, g]
  · simp [routes, channel]

def net := Lift.graph C.routes

theorem loopless : Loopless C.net := Lift.loopless C.routes C.no_self

variable [SemilatticeSup L] [OrderBot L] {h : L → ℝ} {t : ℝ}

def val (h : L → ℝ) (x : I → L) : ℝ :=
  ((k:ℝ)+1) * h (Finset.univ.sup x) -
    ∑ j, condH h ((C.want j).sup x) ((C.given j).sup x)

theorem one_group (sh : Shannon h)
    (x : I → L) (Y W : Slot k → L) (e : I → ℝ) (f : Slot k → ℝ)
    (j : J) (cap : ∀ a, h (W a) ≤ t)
    (data : ∀ i ∈ C.want j, condH h (x i) (W 0 ⊔ (C.given j).sup x) ≤ e i)
    (fill : ∀ a b, a ≠ b → condH h (Y b) (W a ⊔ (C.given j).sup x) ≤ f b) :
    ((k:ℝ)+1) * condH h (Finset.univ.sup Y) (Finset.univ.sup x) +
      condH h ((C.want j).sup x) ((C.given j).sup x) ≤
        ((k:ℝ)+2)*t + (∑ i ∈ C.want j, e i) + ((k:ℝ)+1) * (∑ b, f b) := by
  let X := Finset.univ.sup x
  let A := (C.given j).sup x
  let D := (C.want j).sup x
  have ax : A ≤ X := Finset.sup_mono (Finset.subset_univ _)
  have dx : D ≤ X := Finset.sup_mono (Finset.subset_univ _)
  let g := fun a => (Finset.univ.erase a).sup Y
  have each (a : Slot k) :
      condH h (g a) X + (if a = 0 then condH h D A else 0) ≤
        t + (if a = 0 then ∑ i ∈ C.want j, e i else 0) + ((∑ b, f b) - f a) := by
    have fr : condH h (g a) (W a ⊔ A) ≤ (∑ b, f b) - f a := by
      rw [← Finset.sum_erase_eq_sub (s := Finset.univ) (Finset.mem_univ a)]
      exact (cond_sup_sum sh _ _ _).trans
        (Finset.sum_le_sum fun b hb => fill a b (Finset.mem_erase.mp hb).1.symm)
    have wt := (sh.cond_le (W a) A).trans (cap a)
    by_cases ha : a = 0
    · subst a
      have dr : condH h D (W 0 ⊔ A) ≤ ∑ i ∈ C.want j, e i :=
        (cond_sup_sum sh _ _ _).trans (Finset.sum_le_sum data)
      have qr := sh.via (g 0 ⊔ D) (W 0) A
      have eq := condH_chain h (g 0) D A
      simp only [if_true]
      linarith [sh.csub (g 0) D (W 0 ⊔ A), sh.cdecr (sup_le dx ax) (g 0)]
    · rw [if_neg ha,if_neg ha]
      linarith [sh.cdecr ax (g a),sh.via (g a) (W a) A]
  have r := Finset.sum_le_sum (s := Finset.univ) fun a _ => each a
  have s := shearer sh Finset.univ Y X
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Slot,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at r s
  change ((k:ℝ)+1)*condH h (Finset.univ.sup Y) X + condH h D A ≤ _
  unfold g at r
  linarith

theorem balanced_sum (e : I → ℝ) :
    ∑ j, ∑ i ∈ C.want j, e i = ((k:ℝ)+1) * ∑ i, e i := by
  calc
    _ = ∑ j, ∑ i, if i ∈ C.want j then e i else 0 := by
      simp
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_filter, Finset.sum_const, C.bal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]


abbrev Vertex (I J : Type) (k : ℕ) := Lift.V (Original I J k) (Fill J k) k

def ground (v : Vertex I J k → L) (i : I) : L := v (Lift.root (.inl i))
def fillObs (v : Vertex I J k → L) (j : J) (a : Slot k) : L :=
  v (Lift.root (.inr (j,a)))
def sendObs (v : Vertex I J k → L) (j : J) (a : Slot k) : L :=
  v (Lift.wire (j,a))

omit [Fintype I] in
theorem side_obs (v : Vertex I J k → L) (j : J) (a : Slot k) :
    ((C.channel j a).image Lift.base).sup v =
      sendObs v j a ⊔ (C.given j).sup (ground v) := by
  rw [Finset.sup_image,channel,Finset.sup_insert,Finset.sup_image]
  rfl

theorem charge (sh : Shannon h) (v : Vertex I J k → L)
    (e : Original I J k → ℝ) (cap : ∀ z, h (v z) ≤ t)
    (rules : ∀ r i, condH h (v (Lift.root r)) (Lift.req C.routes v r i) ≤ e r) :
    ((k:ℝ)+1) * h (Lift.orig v) ≤ C.val h (ground v) +
      (Fintype.card J : ℝ)*((k:ℝ)+2)*t + ((k:ℝ)+1) * ∑ r, e r := by
  let X := Finset.univ.sup (ground v)
  let F := fun j => Finset.univ.sup (fillObs v j)
  have up : Lift.orig v ≤ Finset.univ.sup F ⊔ X := by
    apply Finset.sup_le
    rintro (i|⟨j,a⟩) _
    · exact (Finset.le_sup (f := ground v) (Finset.mem_univ i)).trans le_sup_right
    · exact ((Finset.le_sup (f := fillObs v j) (Finset.mem_univ a)).trans
        (Finset.le_sup (f := F) (Finset.mem_univ j))).trans le_sup_left
  have le : h (Lift.orig v) ≤ h X + ∑ j, condH h (F j) X := by
    have u := cond_sup_sum sh Finset.univ F X
    rw [condH] at u
    linarith [sh.mono up]
  have ineq (j : J) :
      ((k:ℝ)+1) * condH h (F j) X +
        condH h ((C.want j).sup (ground v)) ((C.given j).sup (ground v)) ≤
        ((k:ℝ)+2)*t + (∑ i ∈ C.want j, e (.inl i)) +
          ((k:ℝ)+1) * (∑ a, e (.inr (j,a))) := by
    apply C.one_group sh (ground v) (fillObs v j) (sendObs v j)
      (fun i => e (.inl i)) (fun a => e (.inr (j,a))) j (fun a => cap _)
    · intro i hi
      let u : ↥(Finset.univ.filter fun j => i ∈ C.want j) :=
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      have z := rules (.inl i) (C.first i u)
      simp only [Lift.req,Lift.side,routes,Equiv.symm_apply_apply] at z
      rw [← C.side_obs v j 0]
      simp only [Finset.sup_image] at z ⊢
      exact z
    · intro a b ne
      let u : ↥(Finset.univ.erase b) := ⟨a,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
      have z := rules (.inr (j,b)) (skip b u)
      simp only [Lift.req,Lift.side,routes,Equiv.symm_apply_apply] at z
      rw [← C.side_obs v j a]
      simp only [Finset.sup_image] at z ⊢
      exact z
  have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => ineq j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at sum
  rw [C.balanced_sum (fun i => e (.inl i))] at sum
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  unfold val
  have le' := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (k:ℝ)+1)
  unfold X at le' sum
  linarith


theorem saving_violation {r : ℕ} (arith : r * (k+1) = Fintype.card J * (k+2))
    (code : Saves C.net (r + k * Fintype.card (Original I J k))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (x : I → Obs Ω),
      0 < C.val μ.H x := by
  obtain ⟨Ω,fo,μ,v,t,e,_,cap,_,rules,z⟩ := Lift.necessary (D := C.routes) code
  refine ⟨Ω,fo,μ,ground v,?_⟩
  have ar : (r:ℝ) * ((k:ℝ)+1) = Fintype.card J * ((k:ℝ)+2) := by exact_mod_cast arith
  have b := C.charge μ.shannon v e cap rules
  have a := mul_lt_mul_of_pos_left z (by positivity : 0 < (k:ℝ)+1)
  linarith [congrArg (· * t) ar]

end Costs
end Amplify.Index
