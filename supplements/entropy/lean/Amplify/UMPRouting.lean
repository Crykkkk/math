import Amplify.UMPTransport

/-! Partial routes use exactly the physical destinations of the transport. A different discarded scalar slot witnesses each missing assignment. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}

namespace PartialFlow
variable (f : PartialFlow T)

def send (i : I) : f.Domain i ↪ (f.Targets i ⊕ f.Err i) := (f.transport i).choose

def keep (i : I) (a : Fin (T.rule i).k) (v : f.V) : Prop :=
  ∃ h : (T.rule i).meets a (f.loc v), ∃ y, f.send i ⟨(a,v),h⟩ = .inl y

abbrev Selected (i : I) := {p : Fin (T.rule i).k × f.V //
  (T.rule i).meets p.1 (f.loc p.2) ∧ f.keep i p.1 p.2}

theorem sent (i : I) (p : f.Selected i) :
    ∃ y, f.send i ⟨p.val,p.property.1⟩ = .inl y := by
  obtain ⟨h,e⟩ := p.property.2
  exact e

def assign (i : I) : f.Selected i ↪ f.Targets i where
  toFun p := (f.sent i p).choose
  inj' p q h := by
    have he := (f.sent i p).choose_spec.trans
      ((congrArg Sum.inl h).trans (f.sent i q).choose_spec.symm)
    exact Subtype.ext (congrArg (fun x : f.Domain i => x.val) ((f.send i).injective he))

theorem step (i : I) (p : f.Selected i) :
    (T.rule i).reaches (f.loc p.val.2) (f.loc (f.assign i p).2) (f.assign i p).1 :=
  (f.transport i).choose_spec ⟨p.val,p.property.1⟩ _ (f.sent i p).choose_spec

variable [Fintype Q]

def routes : PartialRoutes T where
  V := f.V
  fin := Fintype.ofEquiv _ f.values_equiv
  loc := f.loc
  entry := by
    rintro ⟨st,q,t⟩ h
    change q = T.entry at h
    subst q
    exact f.fresh st (Nat.ne_of_gt (Fin.pos t))
  keep := f.keep
  assign := f.assign
  step := f.step

theorem discarded (i : I) (p : f.routes.Missing i) :
    ∃ y, f.send i ⟨p.val,p.property.1⟩ = .inr y := by
  cases e : f.send i ⟨p.val,p.property.1⟩ with
  | inr y => exact ⟨y,rfl⟩
  | inl y => exact absurd ⟨p.property.1,y,e⟩ p.property.2

def discards (i : I) : f.routes.Missing i ↪ f.Err i where
  toFun p := (f.discarded i p).choose
  inj' p q h := by
    have he := (f.discarded i p).choose_spec.trans
      ((congrArg Sum.inr h).trans (f.discarded i q).choose_spec.symm)
    exact Subtype.ext (congrArg (fun x : f.Domain i => x.val) ((f.send i).injective he))

theorem loss_le (i : I) :
    f.routes.loss i ≤ ∑ st ∈ f.support, f.error i st := by
  refine (Fintype.card_le_of_embedding (f.discards i)).trans ?_
  simp only [Err,Fintype.card_sigma,Fintype.card_fin]
  exact le_of_eq (Finset.sum_attach f.support (f.error i))

theorem lost_le [Fintype I] :
    f.routes.lost ≤ ∑ i, ∑ st ∈ f.support, f.error i st :=
  sum_le_sum (fun i _ => f.loss_le i)

end PartialFlow
end Amplify.U

