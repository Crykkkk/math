import Amplify.Base
import Mathlib.Data.Fintype.Pi

/-! A blank-input machine with a left and a right stack, where each instruction
pops on one side (saturating at the empty stack) and pushes on the other. The
scanned tape symbol can be stored in the control state. -/
namespace Amplify

structure Config (Q A : Type) where
  q : Q
  stack : Bool → List A

structure Act (Q A : Type) where
  q : Q
  s : Bool
  b : A

abbrev Guard (Q A : Type) := Q × (Bool → Option A)

structure Machine (Q A : Type) where
  init : Q
  step : Q → (Bool → Option A) → Option (Act Q A)

variable {Q A : Type}

def Config.top (x : Config Q A) (i : Bool) := (x.stack i).head?
def Config.guard (x : Config Q A) : Guard Q A := (x.q, x.top)

def Config.move (x : Config Q A) (a : Act Q A) : Config Q A :=
  ⟨a.q, fun i => if i = a.s then (x.stack i).tail else a.b :: x.stack i⟩

def Machine.start (M : Machine Q A) : Config Q A := ⟨M.init, fun _ => []⟩
def Machine.action (M : Machine Q A) (r : Guard Q A) := M.step r.1 r.2

def Machine.run (M : Machine Q A) : ℕ → Config Q A
  | 0 => M.start
  | t + 1 =>
    let x := M.run t
    match M.action x.guard with
    | none => x
    | some a => x.move a

def Machine.Stops (M : Machine Q A) : Prop :=
  ∃ t, M.action (M.run t).guard = none

theorem Machine.run_step (M : Machine Q A) (t : ℕ) (a : Act Q A)
    (e : M.action (M.run t).guard = some a) :
    M.run (t+1) = (M.run t).move a := by
  simp [Machine.run, e]

abbrev Col := Fin 3

/-- The other two columns in cyclic order. -/
def first (c : Col) : Col := if c = 0 then 1 else if c = 1 then 2 else 0
def second (c : Col) : Col := if c = 0 then 2 else if c = 1 then 0 else 1

def offset (i : Bool) : ℤ := if i then 1 else -1
def parity (z : ℤ) : Bool := decide (z % 2 = 1)

@[simp] theorem parity_offset (z : ℤ) (i : Bool) :
    parity (z + offset i) = !(parity z) := by
  apply Bool.eq_iff_iff.mpr
  cases i <;> simp [offset, parity] <;> omega

end Amplify
