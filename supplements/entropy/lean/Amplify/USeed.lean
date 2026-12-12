import Amplify.UExec
import Amplify.UTIntegral

/-! Exact side of Lemma 3. Lift the integral tree to the entire stack
alphabet. Off-code stacks carry zero arithmetic mass. The first halting
time is used, so the entry is present exactly once. -/
noncomputable section
namespace Amplify.U.Device
open Classical Finset Tree
variable {Q A B J : Type} [Fintype B] {d : Device Q A B J} {v : List B}

structure Seed (d : Device Q A B J) (v : List B) where
  int : Integral d.bit v
  time : ℕ
  fresh : Fixed.Fresh d.M
  live : ∀ t < time, d.M.action (d.path v t).guard ≠ none
  done : d.M.action (d.path v time).guard = none

theorem seed_exists [Nonempty B] (fresh : Fixed.Fresh d.M) (hv : d.accepts v) :
    Nonempty (Seed d v) := by
  have h := (d.accepts_iff v).mp hv
  exact ⟨⟨(integral d.bit v).some,Nat.find h,fresh,
    fun _ ht => Nat.find_min h ht,Nat.find_spec h⟩⟩

namespace Seed
variable (a : Seed d v)
def atWord (st : Stacks A) (j : Option J) : ℕ :=
  Function.extend d.pile a.int.W (fun _ _ => 0) st j

theorem inside (w : List B) (j : Option J) :
    a.atWord (d.pile w) j = a.int.W w j := by
  rw [atWord,d.pile_inj.extend_apply]

theorem outside (st : Stacks A) (h : ¬∃ w, d.pile w = st) (j : Option J) :
    a.atWord st j = 0 := by
  rw [atWord,Function.extend_apply' _ _ _ h]

theorem outside_child (st : Stacks A) (h : ¬∃ w, d.pile w = st) (j : Option J) (b : B) :
    a.atWord (Gate.cons (d.enc b) st) j = 0 := by
  refine a.outside _ ?_ _
  rintro ⟨w,e⟩
  obtain ⟨u,_,hu⟩ := d.get_prefix e.symm
  exact h ⟨u,hu.symm⟩

def base (st : Stacks A) : Base Q B J → ℕ
  | .run q => d.visits v a.time (a.int.input v) ⟨q,st⟩
  | .value j => a.atWord st j
  | .child j b => a.atWord (Gate.cons (d.enc b) st) j

theorem entry (st : Stacks A) : a.base st (.run d.M.init) =
    if d.pile v = st then a.int.input v else 0 :=
  d.visits_entry v _ a.fresh a.live st

theorem input_at (w : List B) : a.base (d.pile w) (.run d.M.init) = a.int.input w := by
  rw [a.entry]
  by_cases h : w = v
  · subst w; simp
  · rw [if_neg (fun he => h (d.pile_inj he.symm)),a.int.support w h]

theorem value_at (j : Option J) (w : List B) : a.base (d.pile w) (.value j) = a.int.W w j :=
  a.inside w j
theorem child_at (j : Option J) (w : List B) (b : B) :
    a.base (d.pile w) (.child j b) = a.int.W (w ++ [b]) j := by
  rw [base,← d.pile_append,a.inside]

theorem from_tree (w : List B) (j : Option J) :
    d.sum (a.base (d.pile w)) (j,false) = d.sum (a.base (d.pile w)) (j,true) := by
  cases j with
  | none =>
    simp only [Lmass,Rmass,value_at,child_at,input_at,smul_eq_mul]
    exact a.int.mass w
  | some i =>
    simp only [Ldigit,Rdigit,value_at,child_at,smul_eq_mul]
    exact a.int.digit w i

theorem sum_eq (st : Stacks A) (j : Option J) :
    d.sum (a.base st) (j,false) = d.sum (a.base st) (j,true) := by
  by_cases h : ∃ w, d.pile w = st
  · obtain ⟨w,rfl⟩ := h
    exact a.from_tree w j
  have he : a.base st (.run d.M.init) = 0 := by
    rw [a.entry,if_neg (fun e => h ⟨v,e⟩)]
  have hz : ∀ i, a.base st (.value i) = 0 := a.outside st h
  have hb : ∀ i b, a.base st (.child i b) = 0 := a.outside_child st h
  cases j <;> simp [Lmass,Rmass,Ldigit,Rdigit,hz,hb,he]

def weight (x : d.State) (st : Stacks A) : ℕ :=
  match x with
  | .inl b => a.base st b
  | .inr ⟨s,i⟩ => (((d.terms s).take i.val).map (a.base st)).sum

theorem weight_total (st : Stacks A) (s : Side J) :
    a.weight (d.total s) st = d.sum (a.base st) s := by
  simp [weight,total,acc,sum]

theorem balance (i : d.Instr) : Gate.Paid a.weight (d.line i) := by
  cases i with
  | start s t rev =>
    apply Gate.pay_plus
    intro st
    simp [zero,acc,weight]
  | add s i t rev =>
    apply Gate.pay_plus
    intro st
    simp only [weight,acc,List.take_succ_eq_append_getElem i.isLt,List.map_append,
      List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  | equate j t rev =>
    apply Gate.pay_same
    intro st
    rw [a.weight_total,a.weight_total,a.sum_eq]
  | down j b t => exact Gate.pay_push (d.enc b) t (x:=d.child j b) (y:=d.value j) (fun _ => rfl)
  | up j b => exact Gate.pay_pop (d.enc b) (x:=d.child j b) (y:=d.value j) (fun _ => rfl)
  | exec g =>
    apply Gate.pay_machine
    intro x ex
    exact d.visits_next v _ a.done x (d.act g) (by rw [ex,d.act_eq])

end Seed
end Amplify.U.Device
