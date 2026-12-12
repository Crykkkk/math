import Amplify.QueryReduction
import Amplify.ModelInput

/-! The family is indexed here by ordinary input words on a *fixed*
finite-alphabet universal interpreter. The non-enumerability conclusion
is about the word parameter. The reduction to general syntax codes is
separate from this statement. -/
noncomputable section
namespace Amplify.RecBridge
open Turing

theorem word_obstruction :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
    (∀ w : List Alphabet, (leftQuery (modelTM0 P w)).Proper ∧
      (rightQuery (modelTM0 P w)).Proper) ∧
    (¬ REPred (fun w : List Alphabet => Valid
      (posTerms (modelTM0 P w)) (negTerms (modelTM0 P w)))) ∧
    (¬ REPred (fun w : List Alphabet => GroupValid
      (posTerms (modelTM0 P w)) (negTerms (modelTM0 P w)))) ∧
    (¬ REPred (fun w : List Alphabet => (leftQuery (modelTM0 P w)).SetLe
      (rightQuery (modelTM0 P w)))) ∧
    (¬ REPred (fun w : List Alphabet => (leftQuery (modelTM0 P w)).BagLe
      (rightQuery (modelTM0 P w)))) := by
  obtain ⟨L,fin,inh,P,h⟩ := nonhalting_words
  exact ⟨L,fin,inh,P,fun _ => proper_queries _,fun g => h (g.of_eq fun _ => valid_iff _),
    fun g => h (g.of_eq fun _ => group_iff _),
    fun g => h (g.of_eq fun _ => ordinary_set_iff _),
    fun g => h (g.of_eq fun _ => ordinary_bag_iff _)⟩

end Amplify.RecBridge
