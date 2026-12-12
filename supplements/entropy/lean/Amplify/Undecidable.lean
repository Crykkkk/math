import Amplify.Hardness
import Amplify.CompilerEffective
import Amplify.ModelTable

/-! Closed lower bounds on literal natural-number codes. The nonhalting
reduction uses only legal ordinary queries of positive arities. -/
namespace Amplify
open CQ.Code

theorem certificate : Nonempty ReductionCertificate := by
  obtain ⟨L,fin,inh,P,hP⟩ := RecBridge.universal
  obtain ⟨c,hc,e⟩ := compile_effective (postPresentation P)
  refine ⟨⟨fun x => c (RecBridge.codeword x),hc.comp RecBridge.codeword_primrec,
    fun x => (e _).1, fun x h => (e _).2.1 ?_, fun x h => (e _).2.2 ?_⟩⟩
  · exact fun d => h ((hP x).mp d)
  · exact (hP x).mpr h

theorem effective_reduction :
    ∃ f : Nat.Partrec.Code → Instance, Primrec f ∧ ∀ c, Legal (f c) ∧
    (BagLe (f c) ↔ ¬ (c.eval 0).Dom) ∧ (SetLe (f c) ↔ ¬ (c.eval 0).Dom) := by
  obtain ⟨R⟩ := certificate
  exact ⟨R.queries,R.queries_primrec,fun c => ⟨R.legal c,R.bag_equiv c,R.set_equiv c⟩⟩

theorem entropy_hard : CoREHard EncodedInequality.Valid := by
  obtain ⟨R⟩ := certificate
  exact R.entropy fun _ _ => Iff.rfl

theorem bag_hard : CoREHard BagLe := by
  obtain ⟨R⟩ := certificate
  exact R.bags fun _ _ => Iff.rfl

theorem set_hard : CoREHard SetLe := by
  obtain ⟨R⟩ := certificate
  exact R.sets fun _ _ => Iff.rfl

theorem any_bag_solver {P : Instance → Prop} (h : ∀ x, Legal x → (P x ↔ BagLe x)) :
    ¬ REPred P := by
  obtain ⟨R⟩ := certificate
  exact CoREHard.not_re (P:=P) (R.bags h)

theorem any_set_solver {P : Instance → Prop} (h : ∀ x, Legal x → (P x ↔ SetLe x)) :
    ¬ REPred P := by
  obtain ⟨R⟩ := certificate
  exact CoREHard.not_re (P:=P) (R.sets h)

theorem undecidable :
    (¬ ComputablePred EncodedInequality.Valid) ∧
    (¬ ComputablePred BagLe) ∧ (¬ ComputablePred SetLe) :=
  ⟨entropy_hard.undecidable,bag_hard.undecidable,set_hard.undecidable⟩

end Amplify
