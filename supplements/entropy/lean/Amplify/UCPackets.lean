import Amplify.FixedUnary

/-!
A finite alphabet of blocks simulates the original stack alphabet.
The two residual prefixes are stored in finite control. Their *total*
length never exceeds the maximum block length minus one. If a logical
pop uses a buffered letter, two opposite physical moves restore the tape.
-/
noncomputable section
namespace Amplify.U.Packet
open Turing Relation

structure Block (A : Type) (k : ℕ) where
  cells : List A
  pos : 0 < cells.length
  bound : cells.length ≤ k+1

structure Buffer (A : Type) (k : ℕ) where
  stack : Bool → List A
  bound : (stack false).length + (stack true).length ≤ k

variable {A Q : Type} {k : ℕ}

private theorem bounded_ext {n : ℕ} {v w : List A} (hv : v.length ≤ n) (hw : w.length ≤ n)
    (h : ∀ i : Fin n, v[i.val]? = w[i.val]?) : v = w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

instance [Fintype A] : Fintype (Block A k) :=
  Fintype.ofInjective (fun b : Block A k => fun i : Fin (k+1) => b.cells[i.val]?) (by
    rintro ⟨v,_,hv⟩ ⟨w,_,hw⟩ h
    have e : v = w := bounded_ext hv hw (congrFun h)
    subst w
    rfl)

theorem Buffer.le (u : Buffer A k) (i : Bool) : (u.stack i).length ≤ k := by
  have h := u.bound
  cases i <;> omega

instance [Fintype A] : Fintype (Buffer A k) :=
  Fintype.ofInjective (fun u : Buffer A k => fun i : Bool =>
    fun j : Fin k => (u.stack i)[j.val]?) (by
    intro u v h
    have e : u.stack = v.stack :=
      funext fun i => bounded_ext (u.le i) (v.le i) (congrFun (congrFun h i))
    cases u
    cases v
    simp_all only)

inductive State (Q A : Type) (k : ℕ) where
  | live (q : Q) (u : Buffer A k)
  | back (q : Q) (u : Buffer A k) (s : Bool) (saved : Block A k)
  deriving Fintype

def empty : Buffer A k := ⟨fun _ => [], by simp⟩

def cells (b : Option (Block A k)) : List A := (b.map Block.cells).getD []

theorem cells_le (b : Option (Block A k)) : (cells b).tail.length ≤ k := by
  cases b with
  | none => simp [cells]
  | some b => simpa [cells] using (show b.cells.length - 1 ≤ k by have := b.bound; omega)

def read (u : Buffer A k) (t : Bool → Option (Block A k)) (i : Bool) : Option A :=
  (u.stack i ++ cells (t i)).head?

def expand (u : Buffer A k) (p : Bool → List (Block A k)) (i : Bool) : List A :=
  u.stack i ++ (p i).flatMap Block.cells

theorem head_cells (l : List (Block A k)) :
    (l.flatMap Block.cells).head? = (cells l.head?).head? := by
  cases l with
  | nil => rfl
  | cons b l =>
    have hb := b.pos
    simp only [List.flatMap_cons, List.head?_cons, cells, Option.map_some, Option.getD_some]
    cases e : b.cells with
    | nil => simp [e] at hb
    | cons x s => rfl

theorem tail_cells (l : List (Block A k)) :
    (l.flatMap Block.cells).tail = (cells l.head?).tail ++ l.tail.flatMap Block.cells := by
  cases l with
  | nil => rfl
  | cons b l =>
    have hb := b.pos
    simp only [List.flatMap_cons, List.head?_cons, cells, Option.map_some, Option.getD_some,
      List.tail_cons]
    cases e : b.cells with
    | nil => simp [e] at hb
    | cons x s => rfl

theorem read_expanded (u : Buffer A k) (p : Bool → List (Block A k)) :
    read u (fun i => (p i).head?) = fun i => (expand u p i).head? := by
  funext i
  unfold read expand
  cases u.stack i with
  | nil => exact (head_cells (p i)).symm
  | cons a s => rfl

def send (u : Buffer A k) (a : Act Q A) : Block A k :=
  ⟨a.b :: u.stack (!a.s), by simp, by simpa using u.le (!a.s)⟩

def receive (s : Bool) (b : Option (Block A k)) : Buffer A k :=
  ⟨fun i => if i = s then (cells b).tail else [], by
    cases s <;> simpa using cells_le b⟩

def adjust (u : Buffer A k) (a : Act Q A) (h : u.stack a.s ≠ []) : Buffer A k :=
  ⟨fun i => if i = a.s then (u.stack i).tail else a.b :: u.stack i, by
    have hsum := u.bound
    have hp := List.length_pos_iff.mpr h
    cases e : a.s <;> simp [e] at hp ⊢ <;> omega⟩

def chooseBlock (t : Bool → Option (Block A k)) : Option (Bool × Block A k) :=
  match t true with
  | some b => some (true,b)
  | none => (t false).map fun b => (false,b)

theorem chooseBlock_spec (t : Bool → Option (Block A k)) (h : ∃ i b, t i = some b) :
    ∃ s b, chooseBlock t = some (s,b) ∧ t s = some b := by
  cases e : t true with
  | some b => exact ⟨true,b,by simp [chooseBlock,e],e⟩
  | none =>
    obtain ⟨i,b,hi⟩ := h
    cases i with
    | true => simp [e] at hi
    | false => exact ⟨false,b,by simp [chooseBlock,e,hi],hi⟩

def hard (u : Buffer A k) (t : Bool → Option (Block A k)) (a : Act Q A) :
    Act (State Q A k) (Block A k) :=
  ⟨.live a.q (receive a.s (t a.s)),a.s,send u a⟩

def bounce (q : Q) (u : Buffer A k) (p : Bool × Block A k) :
    Act (State Q A k) (Block A k) :=
  ⟨.back q u p.1 p.2,p.1,p.2⟩

open Classical in
def advance (u : Buffer A k) (t : Bool → Option (Block A k)) (a : Act Q A) :
    Option (Act (State Q A k) (Block A k)) :=
  if h : u.stack a.s = [] then some (hard u t a)
  else (chooseBlock t).map (bounce a.q (adjust u a h))

def pack (M : Machine Q A) (k : ℕ) : Machine (State Q A k) (Block A k) where
  init := .live M.init empty
  step
    | .live q u,t => (M.step q (read u t)).bind (advance u t)
    | .back q u s b,_ => some ⟨.live q u,!s,b⟩

def ok (u : Buffer A k) (p : Bool → List (Block A k)) : Prop :=
  (∀ i, u.stack i = []) ∨ ∃ i b, (p i).head? = some b

def tr (x : Config Q A) (y : Config (State Q A k) (Block A k)) : Prop :=
  ∃ q u p, x = ⟨q,expand u p⟩ ∧ y = ⟨.live q u,p⟩ ∧ ok u p

end Amplify.U.Packet
