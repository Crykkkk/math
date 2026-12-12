import Amplify.Undecidable
import Amplify.CQCodeRE

/-! Co-r.e.-completeness for the two absolute-value counting semantics
on ordinary input words. The legal-input restrictions in the reductions
are part of the closed statements below. -/
namespace Amplify
open CQ.Code

theorem bag_complete : CoREComplete BagLe := ⟨bag_hard,not_bag_re⟩
theorem set_complete : CoREComplete SetLe := ⟨set_hard,not_set_re⟩

theorem database :
    CoREComplete BagLe ∧ CoREComplete SetLe ∧
    (∃ f : Nat.Partrec.Code → Instance, Primrec f ∧ ∀ c, Legal (f c) ∧
      (BagLe (f c) ↔ ¬ (c.eval 0).Dom) ∧ (SetLe (f c) ↔ ¬ (c.eval 0).Dom)) :=
  ⟨bag_complete,set_complete,effective_reduction⟩

end Amplify
