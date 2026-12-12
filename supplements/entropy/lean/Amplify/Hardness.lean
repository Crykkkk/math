import Amplify.CQCode
import Mathlib.Computability.Halting

/-! Primitive-recursive many-one reductions. Hardness is proved even against
any predicate that agrees on legal inputs. The behaviour on malformed
syntax is irrelevant. -/
namespace Amplify
open Nat.Partrec (Code)
open CQ.Code

def Nonhalting (c : Code) : Prop := ¬ (c.eval 0).Dom

def CoREHard {β : Type} [Primcodable β] (P : β → Prop) : Prop :=
  ∀ {α : Type} [Primcodable α] (q : α → Prop), REPred (fun x => ¬ q x) →
    ∃ f : α → β, Primrec f ∧ ∀ x, P (f x) ↔ q x

def CoREComplete {β : Type} [Primcodable β] (P : β → Prop) : Prop :=
  CoREHard P ∧ REPred (fun x => ¬ P x)

theorem CoREHard.not_re {β : Type} [Primcodable β] {P : β → Prop}
    (h : CoREHard P) : ¬ REPred P := by
  intro e
  have hn : REPred (fun x => ¬ Nonhalting x) :=
    (ComputablePred.halting_problem_re 0).of_eq (fun _ => not_not.symm)
  obtain ⟨f,p,eq⟩ := h Nonhalting hn
  refine ComputablePred.halting_problem_not_re 0 ?_
  have hr : REPred (fun x => P (f x)) := by
    unfold REPred at *
    exact e.comp p.to_comp
  exact hr.of_eq eq

theorem CoREHard.undecidable {β : Type} [Primcodable β] {P : β → Prop}
    (h : CoREHard P) : ¬ ComputablePred P := fun g => h.not_re g.to_re

theorem nonhalting_hard : CoREHard Nonhalting := by
  intro α inst q h
  unfold REPred Partrec at h
  obtain ⟨c,hc⟩ := Code.exists_code.mp h
  let f (x : α) := Code.comp c (Code.const (Encodable.encode x))
  refine ⟨f,Code.primrec₂_comp.comp (Primrec.const c) (Code.primrec_const.comp Primrec.encode),?_⟩
  intro x
  change ¬ ((Code.eval (Code.const (Encodable.encode x)) 0 >>= c.eval)).Dom ↔ q x
  rw [Code.eval_const, hc]
  simp [Part.bind_eq_bind, Part.assert]

structure ReductionCertificate where
  target : Code → EncodedInequality
  effective : Primrec target
  well : ∀ c, (target c).WellFormed
  valid : ∀ c, Nonhalting c → (target c).Valid
  bad : ∀ c, (c.eval 0).Dom → (target c).BadUniform

namespace ReductionCertificate
variable (R : ReductionCertificate)

def queries (c : Code) := compile (R.target c)

theorem queries_primrec : Primrec R.queries := compile_primrec.comp R.effective

theorem legal (c : Code) : Legal (R.queries c) := compile_legal _ (R.well c)

theorem set_equiv (c : Code) : SetLe (R.queries c) ↔ Nonhalting c :=
  ⟨fun h d => not_set_of_bad _ (R.well c) (R.bad c d) h,
   fun n => set_of_bag _ (bag_of_valid _ (R.well c) (R.valid c n))⟩

theorem bag_equiv (c : Code) : BagLe (R.queries c) ↔ Nonhalting c :=
  ⟨fun h => (R.set_equiv c).mp (set_of_bag _ h),
   fun n => bag_of_valid _ (R.well c) (R.valid c n)⟩

theorem valid_equiv (c : Code) : (R.target c).Valid ↔ Nonhalting c :=
  ⟨fun h => (R.bag_equiv c).mp (bag_of_valid _ (R.well c) h), R.valid c⟩

theorem hardness {β : Type} [Primcodable β] {P : β → Prop} {f : Code → β}
    (hf : Primrec f) (he : ∀ c, P (f c) ↔ Nonhalting c) : CoREHard P := by
  intro α inst q hq
  obtain ⟨g,hg,e⟩ := nonhalting_hard q hq
  exact ⟨_,hf.comp hg,fun x => (he (g x)).trans (e x)⟩

include R

theorem entropy {P : EncodedInequality → Prop}
    (e : ∀ x, x.WellFormed → (P x ↔ x.Valid)) : CoREHard P :=
  hardness R.effective fun c => (e _ (R.well c)).trans (R.valid_equiv c)

theorem bags {P : Instance → Prop}
    (e : ∀ x, Legal x → (P x ↔ BagLe x)) : CoREHard P :=
  hardness R.queries_primrec fun c => (e _ (R.legal c)).trans (R.bag_equiv c)

theorem sets {P : Instance → Prop}
    (e : ∀ x, Legal x → (P x ↔ SetLe x)) : CoREHard P :=
  hardness R.queries_primrec fun c => (e _ (R.legal c)).trans (R.set_equiv c)

end ReductionCertificate
end Amplify
