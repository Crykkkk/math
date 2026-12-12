import Amplify.UData

/-! Finite partial routing for compact sections. A kept source is specified
by its slot and its root. A discarded source loses just the root scalar
in the joint decoder, independently of the lengths of both strings. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type}

structure PartialRoutes (T : Table Q A I) where
  V : Type
  [fin : Fintype V]
  loc : V → Config Q A
  entry : ∀ v, (loc v).q = T.entry → (loc v).stack false = []
  keep : ∀ i, Fin (T.rule i).k → V → Prop
  assign : ∀ i, {p : Fin (T.rule i).k × V //
    (T.rule i).meets p.1 (loc p.2) ∧ keep i p.1 p.2} ↪ Fin (T.rule i).l × V
  step : ∀ i p, (T.rule i).reaches (loc p.val.2) (loc (assign i p).2) (assign i p).1

attribute [instance] PartialRoutes.fin

namespace PartialRoutes
variable {τ : Table Q A I} (R : PartialRoutes τ)

abbrev Active (i : I) := {p : Fin (τ.rule i).k × R.V //
    (τ.rule i).meets p.1 (R.loc p.2) ∧ R.keep i p.1 p.2}
abbrev Missing (i : I) := {p : Fin (τ.rule i).k × R.V //
    (τ.rule i).meets p.1 (R.loc p.2) ∧ ¬ R.keep i p.1 p.2}
def loss (i : I) := Fintype.card (R.Missing i)
def lost [Fintype I] := ∑ i, R.loss i
def count (q : Q) :=
  Fintype.card {v : R.V // (R.loc v).q = q ∧ (R.loc v).stack true = []}
def weight (v : R.V) :=
  1 + ((R.loc v).stack false).length + ((R.loc v).stack true).length

theorem loss_le [Fintype I] (i : I) : R.loss i ≤ R.lost :=
  single_le_sum (f:=R.loss) (fun _ _ => Nat.zero_le _) (mem_univ i)

end PartialRoutes
end Amplify.U
