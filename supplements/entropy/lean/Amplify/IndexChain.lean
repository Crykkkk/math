import Amplify.Shannon
import Mathlib.Data.Fintype.Pi
/-! The single-unicast replacement of a list of demands. Each step has
a fresh pad q and one broadcast B. The two local decoding rules are
B ← old,q and q ← B,U. The terminal receiver uses the last pair. -/
noncomputable section
namespace Amplify.Index
open Classical
variable {L : Type} [SemilatticeSup L] [OrderBot L]
variable {h : L → ℝ} {t : ℝ} {V x p U M q B z : L}

theorem carry (sh : Shannon h) (xm : x ⊔ M ≤ z) (b : B ≤ x ⊔ q)
    (qp : h q ≤ t) :
    condH h M x + condH h q z ≤ condH h M (B ⊔ q) + t := by
  have u := sh.cdecr xm q
  have v := sh.cdecr (show B ⊔ q ≤ x ⊔ q from sup_le b le_sup_right) M
  have r := sh.cond_le q x
  have e : condH h M x + condH h q (x ⊔ M) =
      condH h M (x ⊔ q) + condH h q x := by
    unfold condH
    rw [sup_comm x M, sup_comm x q, sup_left_comm q M]
    ring
  linarith

theorem fresh (sh : Shannon h) (um : U ⊔ M ≤ z) (e : q ≤ B ⊔ U)
    (bp : h B ≤ t) :
    condH h M U + condH h q z ≤ condH h M (B ⊔ q) + t := by
  have u := sh.cdecr um q
  have v := sh.cdecr (show B ⊔ q ≤ B ⊔ U from sup_le le_sup_left e) M
  have r := sh.cond_le B U
  have m := sh.mono (show q ⊔ (U ⊔ M) ≤ M ⊔ (B ⊔ U) from
    sup_le (e.trans le_sup_right) (sup_le (le_sup_right.trans le_sup_right) le_sup_left))
  unfold condH at *
  rw [sup_comm U M] at u m
  linarith

inductive Chain (h : L → ℝ) (t : ℝ) (V : L) : List L → L → L → Prop where
  | start {U : L} (u : U ≤ V) : Chain h t V [U] U ⊥
  | step {us : List L} {x p U q B : L} (prev : Chain h t V us x p)
    (u : U ≤ V) (send : B ≤ x ⊔ q) (recv : q ≤ B ⊔ U)
    (qb : h q ≤ t) (bb : h B ≤ t) :
    Chain h t V (U :: us) (B ⊔ q) (q ⊔ p)

variable {us : List L}

theorem Chain.invariants (c : Chain h t V us x p) (sh : Shannon h) (m : M ≤ V) :
    x ≤ V ⊔ p ∧ condH h p V ≤ ((us.length:ℝ)-1)*t ∧
    ∀ U ∈ us, condH h M U + condH h p V ≤ condH h M x + ((us.length:ℝ)-1)*t := by
  induction c with
  | start u =>
    simp [condH_zero h (bot_le : (⊥ : L) ≤ V),u]
  | @step us x p U q B _ u send recv qb bb ih =>
    obtain ⟨xv,cap,ih⟩ := ih
    refine ⟨?_,?_,?_⟩
    · have xp : x ≤ V ⊔ (q ⊔ p) :=
        xv.trans (sup_le_sup le_rfl le_sup_right)
      exact sup_le (send.trans (sup_le xp (le_sup_left.trans le_sup_right)))
        (le_sup_left.trans le_sup_right)
    · rw [condH_chain, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [sh.cond_le q (p ⊔ V)]
    · intro y hy
      rw [condH_chain, List.length_cons, Nat.cast_add, Nat.cast_one, sup_comm p V]
      rcases List.mem_cons.mp hy with rfl | hy
      · have a := fresh sh (show y ⊔ M ≤ V ⊔ p from (sup_le u m).trans le_sup_left)
          recv bb
        linarith
      · have a := carry sh (show x ⊔ M ≤ V ⊔ p from
          sup_le xv (m.trans le_sup_left)) send qb
        linarith [ih y hy]

theorem Chain.bound (c : Chain h t V us x p) (sh : Shannon h) (m : M ≤ V)
    (finish : M ≤ x) (d : U ∈ us) :
    condH h M U ≤ ((us.length : ℝ)-1)*t - condH h p V := by
  have a := (c.invariants sh m).2.2 U d
  rw [condH_zero h finish] at a
  linarith

theorem cond_sup_sum {I : Type} (sh : Shannon h) (s : Finset I) (f : I → L) (v : L) :
    condH h (s.sup f) v ≤ ∑ i ∈ s, condH h (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [condH]
  | insert a s ha ih =>
    rw [Finset.sup_insert,Finset.sum_insert ha]
    exact (sh.csub _ _ _).trans (add_le_add le_rfl ih)

theorem private_sum {I : Type} [DecidableEq I] (sh : Shannon h)
    (s : Finset I) (f : I → L) (v : L) :
    (∑ i ∈ s, condH h (f i) ((s.erase i).sup f ⊔ v)) ≤ condH h (s.sup f) v := by
  induction s using Finset.induction_on with
  | empty => simp [condH]
  | insert a s ha ih =>
    rw [Finset.sup_insert,condH_chain,Finset.sum_insert ha,Finset.erase_insert ha,add_comm]
    refine add_le_add (le_trans ?_ ih) le_rfl
    exact Finset.sum_le_sum fun i _ => sh.cdecr
      (sup_le_sup (Finset.sup_mono (Finset.erase_subset_erase i (Finset.subset_insert _ _))) le_rfl) _

theorem shearer {I : Type} [DecidableEq I] (sh : Shannon h)
    (s : Finset I) (f : I → L) (v : L) :
    ((s.card:ℝ)-1) * condH h (s.sup f) v ≤
      ∑ i ∈ s, condH h ((s.erase i).sup f) v := by
  have e : ∑ i ∈ s, condH h ((s.erase i).sup f) v =
     ∑ i ∈ s, (condH h (s.sup f) v - condH h (f i) ((s.erase i).sup f ⊔ v)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have eq := condH_chain h (f i) ((s.erase i).sup f) v
    rw [← Finset.sup_insert, Finset.insert_erase hi] at eq
    linarith
  rw [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith [private_sum sh s f v]

end Amplify.Index
