import Amplify.CompilerInterface

/-!
Ordinary finite query codes. An atom is a relation number and a list of variable
numbers. A Boolean CQ is a list of such atoms. The variable set is exactly the set
of numbers occurring in argument positions.
-/

namespace Amplify.CQ.Code

abbrev AtomWord := ℕ × List ℕ
abbrev Word := List AtomWord
abbrev Instance := Word × Word

def Legal (w : Instance) : Prop :=
  ∀ a ∈ w.1 ++ w.2, a.2 ≠ [] ∧
    ∀ b ∈ w.1 ++ w.2, a.1 = b.1 → a.2.length = b.2.length

def vars (q : Word) : Finset ℕ := (q.flatMap Prod.snd).toFinset

/-- A database has finitely many tuples with nonzero multiplicity. -/
structure Data (D : Type) where
  weight : ℕ → List D → ℕ
  finite : {p : ℕ × List D | weight p.1 p.2 ≠ 0}.Finite

def IsSet {D : Type} (d : Data D) : Prop := ∀ r t, d.weight r t ≤ 1

/-- `subst` will only be called on arguments of atoms in the word whose
variables are `s`. Then every lookup succeeds, even on an empty domain. -/
def subst {D : Type} {s : Finset ℕ} (x : s → D) (l : List ℕ) : List D :=
  l.filterMap fun n => if h : n ∈ s then some (x ⟨n,h⟩) else none

def term {D : Type} (d : Data D) (q : Word) (x : vars q → D) : ℕ :=
  (q.map fun a => d.weight a.1 (subst x a.2)).prod

def eval {D : Type} [Fintype D] (d : Data D) (q : Word) : ℕ :=
  ∑ x : vars q → D, term d q x

def BagLe (w : Instance) : Prop :=
  ∀ {D : Type} [Fintype D] (d : Data D), eval d w.1 ≤ eval d w.2

def SetLe (w : Instance) : Prop :=
  ∀ {D : Type} [Fintype D] (d : Data D), IsSet d → eval d w.1 ≤ eval d w.2

theorem set_of_bag (w : Instance) (h : BagLe w) : SetLe w := fun d _ => h d

/-! The following definitions produce lists directly, without access to a law,
a domain, or any halting-time bound. Even and odd variable names ensure that
the two bodies in a disjoint conjunction do not interact. -/

def evenName (i : ℕ) := 2 * i
def oddName (i : ℕ) := 2 * i + 1
def relName (l : List ℕ) := Nat.succ (Encodable.encode l)
def mask (xs s : List ℕ) := xs.filter (fun i => decide (i ∈ s))

def rename (f : ℕ → ℕ) (q : Word) : Word := q.map fun a => (a.1, a.2.map f)
def times (p q : Word) := rename evenName p ++ rename oddName q

def copies (p : Word) : ℕ → Word
  | 0 => []
  | k+1 => times p (copies p k)

def aux (xs s : List ℕ) : AtomWord := (relName (mask xs s), mask xs s)

def block (xs : List ℕ) (P : List (List ℕ)) : Word :=
  (0,xs) :: P.map (aux xs)

def leaves (xs : List ℕ) (k : ℕ) : List (List ℕ) → Word
  | [] => []
  | s :: P => times (List.replicate (k+1) (aux xs s)) (leaves xs k P)

def rootName (i : ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 => evenName (rootName i k)

def newRow (xs s : List ℕ) (k : ℕ) : AtomWord :=
  (0, xs.map fun i => if i ∈ s then evenName (rootName i k) else oddName i)

def star (xs : List ℕ) : List (List ℕ) → Word
  | [] => [(0,xs)]
  | s :: N => newRow xs s N.length :: rename evenName (star xs N)

def compile (F : EncodedInequality) : Instance :=
  (copies (block F.1 F.2.1) (F.2.2.length+1),
    times (star F.1 F.2.2) (leaves F.1 F.2.2.length F.2.1))

end Amplify.CQ.Code
