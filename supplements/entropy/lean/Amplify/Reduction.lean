import Amplify.Amplification
import Amplify.Compiler
import Amplify.Model
import Amplify.CQ

/-! End-to-end equivalences. The entropy predicate quantifies over all finite
probability spaces without an alphabet bound. Both query predicates quantify
over all finite databases, including instances using a common unsorted
domain. The negative direction uses one finite set database directly. -/
noncomputable section
namespace Amplify

def Valid {ι : Type} (P N : List (Finset ι)) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : ι → Obs Ω), 0 ≤ score μ v P N

def GroupValid {ι : Type} (P N : List (Finset ι)) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [AddCommGroup Ω] (v : ι → Obs Ω),
    (∀ l x y d, Obs.rel (v l) (x+d) (y+d) ↔ Obs.rel (v l) x y) →
    0 ≤ score (Law.uniform Ω) v P N

variable {Q A : Type} [Fintype Q] [Fintype A] (M : Machine Q A)

theorem valid_of_runs (d : ¬ M.Stops) : Valid (posTerms M) (negTerms M) := by
  intro Ω fin μ v
  obtain ⟨ε,nn,good,eq⟩ := compile_bound M v μ.shannon
  rw [score,eq]
  exact sub_nonneg.mpr (nonhalting_bound d nn good)

theorem not_group_of_stops (d : M.Stops) : ¬ GroupValid (posTerms M) (negTerms M) := by
  intro h
  obtain ⟨Ω,fin,grp,v,ok,s,hr⟩ := haltingModelUniform M d
  have g := h v hr
  rw [score,compile_zero M v (Law.uniform Ω).shannon ok] at g
  exact (neg_neg_of_pos s).not_ge g

theorem group_of_set {ι : Type} [Fintype ι] (P N : List (Finset ι))
    (d : CQ.SetHolds P N) : GroupValid P N := by
  intro Ω fin grp v hr
  by_contra! h
  exact CQ.not_set_of_bad P N v h hr d

theorem group_iff : GroupValid (posTerms M) (negTerms M) ↔ ¬ M.Stops :=
  ⟨fun g d => not_group_of_stops M d g, fun d _ _ _ v _ => valid_of_runs M d _ v⟩

theorem set_iff : CQ.SetHolds (posTerms M) (negTerms M) ↔ ¬ M.Stops :=
  ⟨fun d => (group_iff M).mp (group_of_set _ _ d),
    fun d => CQ.set_of_bag _ _ (CQ.bag_of_valid _ _ (valid_of_runs M d))⟩

theorem bag_iff : CQ.BagHolds (posTerms M) (negTerms M) ↔ ¬ M.Stops :=
  ⟨fun d => (set_iff M).mp (CQ.set_of_bag _ _ d),
    fun d => CQ.bag_of_valid _ _ (valid_of_runs M d)⟩

theorem valid_iff : Valid (posTerms M) (negTerms M) ↔ ¬ M.Stops :=
  ⟨fun d => (bag_iff M).mp (CQ.bag_of_valid _ _ d), valid_of_runs M⟩

theorem reduction :
    (Valid (posTerms M) (negTerms M) ↔ ¬ M.Stops) ∧
    (GroupValid (posTerms M) (negTerms M) ↔ ¬ M.Stops) ∧
    (CQ.SetHolds (posTerms M) (negTerms M) ↔ ¬ M.Stops) ∧
    (CQ.BagHolds (posTerms M) (negTerms M) ↔ ¬ M.Stops) :=
  ⟨valid_iff M, group_iff M, set_iff M, bag_iff M⟩

end Amplify
