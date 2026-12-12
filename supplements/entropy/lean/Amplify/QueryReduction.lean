import Amplify.Reduction
import Amplify.CQSyntax

/-! The syntax of both queries is independent of all data, laws, witnesses,
and run lengths. Every variable appears and every atom has positive arity. -/
noncomputable section
namespace Amplify
open Classical
variable {Q A : Type} [Fintype Q] [Fintype A] (M : Machine Q A)

def leftQuery := CQ.queryA (posTerms M) (negTerms M)
def rightQuery := CQ.queryB (posTerms M) (negTerms M)

theorem proper_queries : (leftQuery M).Proper ∧ (rightQuery M).Proper := by
  letI : Nonempty (Label Q A) := ⟨(false,.inl (.frame 0))⟩
  exact ⟨CQ.properA _ _ (posTerms_nonempty M), CQ.properB _ _ (posTerms_nonempty M)⟩

theorem ordinary_bag_iff : (leftQuery M).BagLe (rightQuery M) ↔ ¬ M.Stops :=
  (CQ.query_bag_iff _ _).trans (bag_iff M)

theorem ordinary_set_iff : (leftQuery M).SetLe (rightQuery M) ↔ ¬ M.Stops :=
  (CQ.query_set_iff _ _).trans (set_iff M)

theorem ordinary_reduction :
    (leftQuery M).Proper ∧ (rightQuery M).Proper ∧
    ((leftQuery M).SetLe (rightQuery M) ↔ ¬ M.Stops) ∧
    ((leftQuery M).BagLe (rightQuery M) ↔ ¬ M.Stops) :=
  ⟨(proper_queries M).1, (proper_queries M).2, ordinary_set_iff M, ordinary_bag_iff M⟩

end Amplify
