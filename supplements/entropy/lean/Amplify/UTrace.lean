import Amplify.ULaws

/-! Numerical interface of Lemma 2. The potential for all steps is in one
extension, not recomputed on a different chain after each instruction. -/
noncomputable section
namespace Amplify.U
open Finset
variable {Q A I : Type} {T : Table Q A I}

abbrev Stacks (A : Type) := Bool → List A

namespace Rule
variable (r : Rule Q A)

def dest (z : ℤ) := if r.moving then z + offset r.dir else z
def span (st : Stacks A) :=
  if r.moving then
    max (if r.pop then (st r.dir).length else 0) 1 +
    (if r.push then (st (!r.dir)).length else 0) + 1
  else (st true).length + 1

def Updates (st st' : Stacks A) : Prop :=
  (∀ s, r.active s → (st s).head? = r.top s) ∧
  (r.pop = true → st' r.dir = (st r.dir).tail) ∧
  (r.push = true → st' (!r.dir) = r.write :: st (!r.dir)) ∧
  (r.moving = false → st' true = st true)
end Rule

def Fits (N : ℕ) (both : Bool) (z : ℤ) (st : Stacks A) : Prop :=
  -(N:ℤ) ≤ z ∧ z ≤ N ∧ ∀ s, (both = true ∨ s = true) →
    -(N:ℤ) ≤ z + ((st s).length:ℤ) * offset s ∧ z + ((st s).length:ℤ) * offset s ≤ N

structure Trace (T : Table Q A I) (δ F : ℝ) (empty : Q → ℝ) (N : ℕ) where
  d : Bool → ℤ → Q → Stacks A → ℝ
  bounds : ∀ b z q st, Fits N b z st → 0 ≤ d b z q st ∧ d b z q st ≤ F
  read : ∀ q, d false 0 q (fun _ => []) = empty q
  entry : ∀ z st, st false = [] → Fits N true z st →
    d false z T.entry st ≤ d true z T.entry st + 3*δ
  step : ∀ (i : I) z st st', let r := T.rule i
    r.Updates st st' → Fits N r.both z st →
    -(N:ℤ) ≤ r.dest z → r.dest z ≤ N →
    (∑ a, d r.both z (r.old a) st) ≤
      (∑ j, d r.both (r.dest z) (r.new j) st') + (r.span st:ℝ) * (4096*δ)

end Amplify.U
