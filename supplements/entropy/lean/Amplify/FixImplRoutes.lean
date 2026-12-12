import Amplify.FixImplData

/-! The finite root routing problem. Only root vectors are routed here.
All positive-depth digit vectors will use the same assigned port. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

structure Vertex (Q A : Type) where
  state : State Q
  stack : Bool → List A

namespace Vertex
def meets (v : Vertex Q A) (a : A) (r : Tag M) : Prop :=
  v.state = r.old ∧ (v.stack r.dir).head? = r.popTop a ∧
    (r.both = true → (v.stack (!r.dir)).head? = r.keepTop)
def reaches (v w : Vertex Q A) (a : A) (r : Tag M) (j : Fin r.l) : Prop :=
  w.state = r.new j ∧ w.stack r.dir = (v.stack r.dir).tail ∧
    (r.both = true → w.stack (!r.dir) = r.write a :: v.stack (!r.dir))
def start (v : Vertex Q A) : Prop :=
  v.state = .load ∧ (v.stack false).head? = none ∧ (v.stack true).head? = none
def finish (v : Vertex Q A) : Prop := v.state = .back ∧ (v.stack true).head? = none
end Vertex

structure Routes (M : Machine Q A) (a : A) (n : ℕ) where
  V : Type
  [fin : Fintype V]
  loc : V → Vertex Q A
  assign : ∀ r : Tag M, Fin r.k × {v : V // (loc v).meets a r} ↪ Fin r.l × V
  step : ∀ r p, (loc p.2.val).reaches (loc (assign r p).2) a r (assign r p).1
  start : Fintype.card {v : V // (loc v).start} = 4^n
  finish : Fintype.card {v : V // (loc v).finish} = 1
  count : 3 * Fintype.card {v : V // (loc v).state = .load} + 4^n = 16^n

attribute [instance] Routes.fin
end Amplify.Fixed.Impl
