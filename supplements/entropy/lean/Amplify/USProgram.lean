import Amplify.UExec
import Amplify.UMCube

/-! A table for compact sections. Entry is the mass control, and a
running sum for each coordinate enforces the stream recursion. A rejecting
configuration has one source slot and an empty list of destination slots. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset Gate

abbrev Dev (Q A J : Type) := Device Q A (J → Bool) J
abbrev Word (J : Type) := List (J → Bool)
variable {Q A J : Type}

inductive Base (Q J : Type)
  | run (q : Q)
  | digit (j : J)
  | slack (j : J)
  | shift (i : Option J) (b : J → Bool)
  deriving Fintype

def termsFor (i : Option J) (b : J → Bool) : List (Base Q J) :=
  .shift i b :: if i.elim true (fun j => b j) then [.shift none b] else []

variable [Fintype J]
def terms (Q : Type) (i : Option J) :=
  univ.toList.flatMap (termsFor (Q:=Q) i)
abbrev Acc (Q J : Type) [Fintype J] := (i : Option J) × Fin ((terms Q i).length + 1)
abbrev State (Q J : Type) [Fintype J] := Base Q J ⊕ Acc Q J

def run (q : Q) : State Q J := .inl (.run q)
def read (d : Dev Q A J) (i : Option J) : State Q J :=
  i.elim (run d.M.init) fun j => .inl (.digit j)
def slack (j : J) : State Q J := .inl (.slack j)
def child (i : Option J) (b : J → Bool) : State Q J := .inl (.shift i b)
def acc (i : Option J) (n : ℕ) (h : n ≤ (terms Q i).length) : State Q J :=
  .inr ⟨i,⟨n,Nat.lt_succ_of_le h⟩⟩
def total (i : Option J) : State Q J := acc i (terms Q i).length le_rfl
def zero (i : Option J) : State Q J := acc i 0 (Nat.zero_le _)

def advance (g : Guard Q A) (a : Act Q A) : Rule (State Q J) A :=
  ⟨1,2,one (run g.1),two (run a.q) (run a.q),by decide,
    a.s,true,true,g.2,a.b,by simp,by simp⟩

def reject (pad : A) (g : Guard Q A) : Rule (State Q J) A :=
  ⟨1,0,one (run g.1),Fin.elim0,by decide,true,true,true,g.2,pad,by simp,by simp⟩

inductive Instr (Q A J : Type) [Fintype J]
  | start (i : Option J) (t : Option A) (rev : Bool)
  | add (i : Option J) (n : Fin (terms Q i).length) (t : Option A) (rev : Bool)
  | same (i : Option J) (t : Option A) (rev : Bool)
  | cap (j : J) (t : Option A) (rev : Bool)
  | down (i : Option J) (b : J → Bool) (t : Option A)
  | up (i : Option J) (b : J → Bool)
  | execute (g : Guard Q A)
  deriving Fintype

def line (d : Dev Q A J) : Instr Q A J → Rule (State Q J) A
  | .start i t rev => Gate.plus d.pad t (zero i) (zero i) (zero i) rev
  | .add i n t rev => Gate.plus d.pad t (acc i n.val n.isLt.le) (.inl (terms Q i)[n.val])
      (acc i (n.val+1) n.isLt) rev
  | .same i t rev => Gate.same d.pad t (read d i) (total i) rev
  | .cap j t rev => Gate.plus d.pad t (read d (some j)) (slack j) (read d none) rev
  | .down i b t => Gate.push (d.enc b) t (child i b) (read d i)
  | .up i b => Gate.pop (d.enc b) (child i b) (read d i)
  | .execute g => (d.M.action g).elim (reject d.pad g) (advance g)

def table (d : Dev Q A J) : Table (State Q J) A (Instr Q A J) :=
  ⟨run d.M.init, line d⟩

theorem advance_shift (g : Guard Q A) (a : Act Q A) (st : Stacks A) :
    (advance (J:=J) g a).shift st = (Config.move ⟨g.1,st⟩ a).stack := by
  funext s
  cases s <;> cases e : a.s <;> simp [advance,Rule.shift,Config.move,e]

variable {R : Type} [AddCommMonoid R] (f : Base Q J → R)
def sum (i : Option J) := ((terms Q i).map f).sum

theorem sum_terms (i : Option J) :
    sum f i = ∑ b, (f (.shift i b) +
      if i.elim true (fun j => b j) then f (.shift none b) else 0) := by
  let g := fun b : J → Bool => f (.shift i b) +
    if i.elim true (fun j => b j) then f (.shift none b) else 0
  have h (l : List (J → Bool)) :
      ((l.flatMap (termsFor i)).map f).sum = (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
      cases e : i.elim true (fun j => b j) <;> simp [termsFor,g,e]
  simp [sum,terms,h,Finset.sum_map_toList,g]

theorem sum_mass :
    sum f none = 2 • ∑ b, f (.shift none b) := by
  simp [sum_terms,two_smul,Finset.sum_add_distrib]

theorem sum_digit (j : J) :
    sum f (some j) = ∑ b, (f (.shift (some j) b) + if b j then f (.shift none b) else 0) := by
  simp [sum_terms]
end Amplify.U.Stream
