import Amplify.USProgram
import Amplify.UCRunTotal
import Amplify.UMPFlow

/-! Finite approximations to a live prefix. Arithmetic values have the
same denominator as the attenuated execution. Only the comparison at
the terminal prefix and the last execution layers may be unpaid. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {Q A J : Type} {d : Dev Q A J} {v : Word J}

def amount (v w : Word J) (i : Option J) := i.elim (mass v w) (coord v w)
theorem amount_le (v w : Word J) (i : Option J) : amount v w i ≤ mass v w := by
  cases i with
  | none => exact le_rfl
  | some j => exact coord_le v w j

def atPile (d : Dev Q A J) (v : Word J) (st : Stacks A) (i : Option J) :=
  Function.extend d.pile (fun w => amount v w i) (fun _ => 0) st

theorem pile_in (w : Word J) (i : Option J) : atPile d v (d.pile w) i = amount v w i :=
  d.pile_inj.extend_apply _ _ _
theorem pile_out {st : Stacks A} (h : ¬∃ w, d.pile w = st) (i : Option J) :
    atPile d v st i = 0 := Function.extend_apply' _ _ _ h
theorem child_in (w : Word J) (i : Option J) (b : J → Bool) :
    atPile d v (Gate.cons (d.enc b) (d.pile w)) i = amount v (w++[b]) i := by
  rw [← d.pile_append,pile_in]
theorem child_out {st : Stacks A} (h : ¬∃ w, d.pile w = st) (i : Option J) (b : J → Bool) :
    atPile d v (Gate.cons (d.enc b) st) i = 0 := by
  refine pile_out ?_ _
  rintro ⟨w,e⟩
  obtain ⟨u,_,hu⟩ := d.get_prefix e.symm
  exact h ⟨u,hu.symm⟩

def resource (d : Dev Q A J) (v : Word J) (st : Stacks A) := atPile d v st none
theorem resource_zero (w : Word J) : resource d v (d.pile w) = mass v w :=
  pile_in _ _

theorem pile_le (st : Stacks A) (i : Option J) : atPile d v st i ≤ resource d v st := by
  by_cases h : ∃ w, d.pile w = st
  · obtain ⟨w,rfl⟩ := h
    rw [resource_zero,pile_in]
    exact amount_le _ _ _
  rw [pile_out h]; exact Nat.zero_le _

theorem child_le [Fintype J] (st : Stacks A) (i : Option J) (b : J → Bool) :
    atPile d v (Gate.cons (d.enc b) st) i ≤ resource d v st := by
  by_cases h : ∃ w, d.pile w = st
  · obtain ⟨w,rfl⟩ := h
    rw [resource_zero,child_in]
    apply (amount_le _ _ i).trans
    have e := single_le_sum (f:=fun a => mass v (w++[a])) (fun _ _ => Nat.zero_le _) (mem_univ b)
    rw [mass_step v w]
    exact e.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _))
  rw [child_out h]; exact Nat.zero_le _

theorem occupied {st : Stacks A} (h : resource d v st ≠ 0) :
    st ∈ (prefixes v).image d.pile := by
  by_cases p : ∃ w, d.pile w = st
  · obtain ⟨w,rfl⟩ := p
    rw [resource_zero] at h
    exact mem_image.mpr ⟨w,mem_prefixes.mpr (mass_support.mp h),rfl⟩
  exact absurd (pile_out p none) h

def last (d : Dev Q A J) (v : Word J) (st : Stacks A) :=
  if d.pile v = st then 2^v.length else (0:ℕ)

namespace Runs
variable (r : Runs d v)
def base (st : Stacks A) : Base Q J → ℕ
  | .run q => r.work ⟨q,st⟩
  | .digit j => atPile d v st (some j)
  | .slack j => resource d v st - atPile d v st (some j)
  | .shift i b => atPile d v (Gate.cons (d.enc b) st) i

variable [Fintype J]
def weight (q : State Q J) (st : Stacks A) :=
  match q with
  | .inl b => r.base st b
  | .inr ⟨i,n⟩ => (((terms Q i).take n).map (r.base st)).sum

theorem read_weight (i : Option J) (st : Stacks A) :
    r.weight (read d i) st = atPile d v st i := by
  cases i with
  | none => exact r.entry st
  | some j => rfl

theorem total_weight (i : Option J) (st : Stacks A) :
    r.weight (Stream.total i) st = sum (r.base st) i := by
  simp [weight,Stream.total,acc,sum]

theorem discrepancy (i : Option J) (st : Stacks A) :
    r.weight (read d i) st = r.weight (Stream.total i) st +
      if i = none then last d v st else 0 := by
  rw [r.read_weight,r.total_weight]
  by_cases h : ∃ w, d.pile w = st
  · obtain ⟨w,rfl⟩ := h
    rw [pile_in]
    cases i with
    | none =>
      simp only [sum_mass,base,child_in,amount,Option.elim_none,last,
        d.pile_inj.eq_iff,smul_eq_mul,if_true]
      simpa only [eq_comm (a:=v) (b:=w)] using mass_step v w
    | some j =>
      simp only [sum_digit,base,child_in,amount,Option.elim_none,Option.elim_some,
        reduceCtorEq,if_false,add_zero]
      exact coord_step v w j
  · have e : d.pile v ≠ st := fun p => h ⟨v,p⟩
    cases i <;> simp [sum_terms,base,pile_out h,child_out h,last,e]

end Runs
end Amplify.U.Stream
