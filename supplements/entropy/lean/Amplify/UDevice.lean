import Amplify.UGates

/-! A finite table computed from a finite machine, an injective input
alphabet and a Boolean vector attached to each input letter. A running
sum has one control for each prefix of each side of each equation. -/
noncomputable section
namespace Amplify.U
open Finset Classical
variable {Q A B J : Type}

structure Device (Q A B J : Type) where
  M : Machine Q A
  enc : B ↪ A
  bit : B → J → Bool
  pad : A

namespace Device
open Tree

inductive Base (Q B J : Type) where
  | run (q : Q)
  | value (i : Option J)
  | child (i : Option J) (b : B)
  deriving Fintype

abbrev Side (J : Type) := Option J × Bool
variable [Fintype B] (d : Device Q A B J)

def parts (j : J) (b : B) : List (Base Q B J) :=
  .child (some j) b :: if d.bit b j then [.child none b] else []

def terms : Side J → List (Base Q B J)
  | (none,false) => List.replicate (q B) (.value none)
  | (some j,false) => List.replicate (2*q B) (.value (some j))
  | (none,true) => .run d.M.init :: univ.toList.map (.child none)
  | (some j,true) => univ.toList.flatMap (d.parts j)

abbrev Acc := (s : Side J) × Fin ((d.terms s).length + 1)
abbrev State := Base Q B J ⊕ d.Acc

def run (a : Q) : d.State := .inl (.run a)
def value (j : Option J) : d.State := .inl (.value j)
def child (j : Option J) (b : B) : d.State := .inl (.child j b)
def acc (s : Side J) (n : ℕ) (h : n ≤ (d.terms s).length) : d.State :=
  .inr ⟨s,⟨n,Nat.lt_succ_of_le h⟩⟩
def total (s : Side J) := d.acc s (d.terms s).length le_rfl
def zero (s : Side J) := d.acc s 0 (Nat.zero_le _)

abbrev Live := {g : Guard Q A // d.M.action g ≠ none}
def act (g : d.Live) := (d.M.action g.val).get (Option.isSome_iff_ne_none.mpr g.property)
omit [Fintype B] in
theorem act_eq (g : d.Live) : d.M.action g.val = some (d.act g) := (Option.some_get _).symm

inductive Instr (d : Device Q A B J) where
  | start (s : Side J) (t : Option A) (rev : Bool)
  | add (s : Side J) (i : Fin (d.terms s).length) (t : Option A) (rev : Bool)
  | equate (j : Option J) (t : Option A) (rev : Bool)
  | down (j : Option J) (b : B) (t : Option A)
  | up (j : Option J) (b : B)
  | exec (g : d.Live)
  deriving Fintype

def line : d.Instr → Rule d.State A
  | .start s t rev => Gate.plus d.pad t (d.zero s) (d.zero s) (d.zero s) rev
  | .add s i t rev => Gate.plus d.pad t (d.acc s i.val i.isLt.le) (.inl (d.terms s)[i.val])
      (d.acc s (i.val+1) i.isLt) rev
  | .equate j t rev => Gate.same d.pad t (d.total (j,false)) (d.total (j,true)) rev
  | .down j b t => Gate.push (d.enc b) t (d.child j b) (d.value j)
  | .up j b => Gate.pop (d.enc b) (d.child j b) (d.value j)
  | .exec g => Gate.machine d.run g.val (d.act g)

def table : Table d.State A d.Instr := ⟨d.run d.M.init,d.line⟩

section
omit [Fintype B]
/-- Physical pile store the reverse of the input word. -/
def pile (w : List B) : Stacks A := Post.stack [] (w.reverse.map d.enc)
def initial (w : List B) : Config Q A := ⟨d.M.init,d.pile w⟩

@[simp] theorem pile_right (w : List B) : d.pile w true = w.reverse.map d.enc := rfl
@[simp] theorem pile_left (w : List B) : d.pile w false = [] := rfl
@[simp] theorem pile_nil : d.pile [] = fun _ => [] := by funext i; cases i <;> rfl
theorem pile_inj : Function.Injective d.pile := by
  intro w u h
  apply List.reverse_injective
  apply List.map_injective_iff.mpr d.enc.injective
  exact congrFun h true

theorem pile_append (w : List B) (b : B) :
    d.pile (w ++ [b]) = Gate.cons (d.enc b) (d.pile w) := by
  funext i
  cases i
  · rfl
  · simp [Gate.cons]

theorem get_prefix {w : List B} {b : B} {st : Stacks A}
    (e : Gate.cons (d.enc b) st = d.pile w) :
    ∃ u, w = u ++ [b] ∧ st = d.pile u := by
  induction w using List.reverseRecOn with
  | nil =>
    have h := congrFun e true
    simp [Gate.cons] at h
  | append_singleton u a _ =>
    rw [d.pile_append] at e
    have h := List.cons.inj (congrFun e true)
    rw [d.enc.injective h.1]
    refine ⟨u,rfl,?_⟩
    funext s
    cases s
    · exact congrFun e false
    · exact h.2

end

section Terms
variable {R : Type} [AddCommMonoid R] (u : Base Q B J → R)
def sum (s : Side J) := ((d.terms s).map u).sum

theorem Lmass : d.sum u (none,false) = q B • u (.value none) := by
  simp [sum,terms]
theorem Ldigit (j : J) : d.sum u (some j,false) = (2*q B) • u (.value (some j)) := by
  simp [sum,terms]
theorem Rmass : d.sum u (none,true) = u (.run d.M.init) + ∑ b, u (.child none b) := by
  simp [sum,terms,Function.comp_def,Finset.sum_map_toList]
theorem Rdigit (j : J) : d.sum u (some j,true) =
    ∑ b, (u (.child (some j) b) + if d.bit b j then u (.child none b) else 0) := by
  let f := fun b => u (.child (some j) b) + if d.bit b j then u (.child none b) else 0
  have h (l : List B) : ((l.flatMap (d.parts j)).map u).sum = (l.map f).sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
      cases he : d.bit b j <;> simp [parts,he,f]
  rw [sum,terms,h,Finset.sum_map_toList]
end Terms
end Device
end Amplify.U
