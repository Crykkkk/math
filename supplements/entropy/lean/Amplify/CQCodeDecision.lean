import Amplify.CQCodeBase
import Mathlib.Computability.Halting

/-! Syntactic legality and search over certificates. -/
namespace Amplify.CQ.Code
open Primrec

theorem legal_prim : PrimrecPred Legal := by
  have ha : PrimrecRel fun b a : AtomWord =>
      a.1 ≠ b.1 ∨ a.2.length = b.2.length :=
    (PrimrecPred.or (Primrec.eq.comp (fst.comp snd) (fst.comp fst)).not
      (Primrec.eq.comp (list_length.comp (snd.comp snd))
        (list_length.comp (snd.comp fst)))).primrecRel
  have hb : PrimrecRel fun (a : AtomWord) (l : Word) =>
      a.2 ≠ [] ∧ ∀ b ∈ l, a.1 ≠ b.1 ∨ a.2.length = b.2.length :=
    ((Primrec.eq.comp (snd.comp fst) (const [])).not.and
      (ha.forall_mem_list.comp snd fst)).primrecRel
  have hc : Primrec fun p : Instance => p.1 ++ p.2 := list_append.comp fst snd
  refine (hb.forall_mem_list.comp hc hc).of_eq ?_
  intro p
  simp only [Legal,imp_iff_not_or]

theorem legal_computable : ComputablePred Legal := legal_prim.computablePred

theorem re_exists {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    (p : X → Y → Prop) [DecidableRel p] (hp : PrimrecRel p) :
    REPred (fun x => ∃ y, p x y) := by
  let read (n : ℕ) := (Encodable.decode n : Option Y).getD default
  have hr : Primrec read := option_getD.comp Primrec.decode (const default)
  have ht : Primrec fun a : X × ℕ => decide (p a.1 (read a.2)) :=
    hp.decide.comp fst (hr.comp snd)
  have hpart : Partrec₂ fun x n => Part.some (decide (p x (read n))) := ht.to_comp.partrec
  apply ((Partrec.rfind hpart).dom_re).of_eq
  intro x
  simp only [Nat.rfind_dom,Part.mem_some_iff,eq_comm (a := true),decide_eq_true_eq]
  constructor
  · rintro ⟨n,h,_⟩
    exact ⟨read n,h⟩
  · rintro ⟨y,hy⟩
    exact ⟨Encodable.encode y, by simpa [read] using hy, fun {_} _ => trivial⟩

abbrev Table := List (AtomWord × ℕ)
abbrev Certificate := ℕ × Table
abbrev Assignment := List (ℕ × ℕ)

def readTable {α : Type} [DecidableEq α] (t : List (α × ℕ)) (k : α) : ℕ :=
  t.foldr (fun a r => if a.1 = k then a.2 else r) 0

def keys (q : Word) : List ℕ := (q.flatMap Prod.snd).dedup

def assign (n : ℕ) : List ℕ → List Assignment
  | [] => [[]]
  | v::l => (List.range n).flatMap fun i => (assign n l).map fun y => (v,i)::y

def limit (binary : Bool) (n : ℕ) : ℕ := if binary then min n 1 else n

def atomValue (binary : Bool) (t : Table) (y : Assignment) (a : AtomWord) : ℕ :=
  limit binary (readTable t (a.1, a.2.map (readTable y)))

def rowValue (binary : Bool) (t : Table) (q : Word) (y : Assignment) : ℕ :=
  (q.map (atomValue binary t y)).prod

def valueCode (binary : Bool) (c : Certificate) (q : Word) : ℕ :=
  ((assign c.1 (keys q)).map (rowValue binary c.2 q)).sum

end Amplify.CQ.Code
