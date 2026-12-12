import Amplify.Database
import Amplify.EmpiricalWrite
import Amplify.EmpiricalRead
import Amplify.EmpiricalPrim

/-! All three decision problems are co-recursively-enumerable complete.
The semantics use arbitrary finite probability spaces or arbitrary finite
databases. Reductions work against all recursively enumerable complements. -/
namespace Amplify
open CQ.Code

theorem entropy_upper : REPred (fun F => ¬ EncodedInequality.Valid F) := by
  apply Empirical.re_search.of_eq
  intro F
  constructor
  · rintro ⟨t,h⟩ valid
    obtain ⟨hp,hs⟩ := (Empirical.check_spec F t).mp h
    exact (not_lt.mpr (valid _ _)) hs
  · intro h
    obtain ⟨t,d⟩ := Empirical.exists_data F h
    exact ⟨t, (Empirical.check_spec F t).mpr d⟩

theorem entropy_complete : CoREComplete EncodedInequality.Valid :=
  ⟨entropy_hard,entropy_upper⟩

theorem main :
    CoREComplete EncodedInequality.Valid ∧
    CoREComplete BagLe ∧ CoREComplete SetLe :=
  ⟨entropy_complete,bag_complete,set_complete⟩

end Amplify
