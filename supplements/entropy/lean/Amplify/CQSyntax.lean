import Amplify.CQ
import Amplify.CQSyntaxStar

/-!
An explicit compiler to a pair of ordinary Boolean CQs. The raw evaluation
lemmas allow empty argument sets. The compiler drops zero-entropy terms
from the positive list to ensure all auxiliary atoms have positive arity.
-/
namespace Amplify.CQ
open Classical
variable {ι D : Type}

def oneLeaf (k : ℕ) (S : Finset ι) : Query ι :=
  ⟨S, inferInstance, List.replicate (k+1) (.aux S id)⟩

def allLeaves (k : ℕ) : List (Finset ι) → Query ι
  | [] => Query.unit ι
  | S :: P => (oneLeaf k S).times (allLeaves k P)

theorem proper_oneLeaf (k : ℕ) (S : Finset ι) (h : S.Nonempty) :
    (oneLeaf k S).Proper := by
  constructor
  · intro v
    exact ⟨Atom.aux S id, List.mem_replicate.mpr ⟨Nat.succ_ne_zero _,rfl⟩, ⟨v,rfl⟩⟩
  · intro a ha
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    exact h

theorem proper_allLeaves (k : ℕ) (P : List (Finset ι)) (h : ∀ S ∈ P, S.Nonempty) :
    (allLeaves k P).Proper := by
  induction P with
  | nil => exact Query.proper_unit _
  | cons S P ih =>
    rw [List.forall_mem_cons] at h
    exact Query.proper_times (proper_oneLeaf k S h.1) (ih h.2)

theorem eval_oneLeaf [Fintype D] (db : DB ι D) (k : ℕ) (S : Finset ι) :
    (oneLeaf k S).eval db = count (fun u => db.U S u ^ (k+1)) := by
  unfold Query.eval count
  let e : ((oneLeaf k S).Var → D) ≃ (S → D) := Equiv.refl _
  apply Fintype.sum_equiv e
  intro u
  simp only [Query.term, oneLeaf, List.map_replicate, List.prod_replicate]
  rfl

theorem eval_allLeaves [Fintype D] (db : DB ι D) (k : ℕ) (P : List (Finset ι)) :
    (allLeaves k P).eval db = leaves db (k+1) P := by
  induction P with
  | nil => simp [allLeaves, Query.eval_unit]
  | cons S P ih =>
    rw [allLeaves, Query.eval_times, ih, eval_oneLeaf, leaves_cons]

variable [Fintype ι]

def oneBlock (P : List (Finset ι)) : Query ι :=
  ⟨ι, inferInstance, .full id :: P.map (fun S => .aux S Subtype.val)⟩

theorem proper_oneBlock [Nonempty ι] (P : List (Finset ι)) (h : ∀ S ∈ P, S.Nonempty) :
    (oneBlock P).Proper := by
  constructor
  · intro v
    exact ⟨_, List.mem_cons_self, ⟨v,rfl⟩⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ‹Nonempty ι›
    · obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hm
      exact h S hS

theorem eval_oneBlock [Fintype D] (db : DB ι D) (P : List (Finset ι)) :
    (oneBlock P).eval db = count (block db P) := by
  unfold Query.eval count
  apply Finset.sum_congr rfl
  intro x _
  simp only [Query.term, oneBlock, List.map_cons, List.map_map, List.prod_cons]
  rfl

def queryA (P N : List (Finset ι)) : Query ι :=
  (oneBlock P).copies (N.length+1)

theorem evalA [Fintype D] (db : DB ι D) (P N : List (Finset ι)) :
    (queryA P N).eval db = valA db P N := by
  rw [queryA, Query.eval_copies, eval_oneBlock, valA]

theorem properA [Nonempty ι] (P N : List (Finset ι)) (h : ∀ S ∈ P, S.Nonempty) :
    (queryA P N).Proper := Query.proper_copies (proper_oneBlock P h) _

variable [deq : DecidableEq ι]

def queryB (P N : List (Finset ι)) : Query ι :=
  (Rooted.make N).q.times (allLeaves N.length P)

theorem evalB [Fintype D] (db : DB ι D) (P N : List (Finset ι)) :
    (queryB P N).eval db = valB db P N := by
  have hd : deq = (fun x y : ι => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst deq
  rw [queryB, Query.eval_times, eval_allLeaves, Rooted.eval_make, valB]

theorem properB [Nonempty ι] (P N : List (Finset ι)) (h : ∀ S ∈ P, S.Nonempty) :
    (queryB P N).Proper :=
  Query.proper_times (Rooted.proper_make N) (proper_allLeaves N.length P h)

def Query.BagLe (q r : Query ι) : Prop :=
  ∀ {D : Type} [Fintype D] (db : DB ι D), q.eval db ≤ r.eval db

def Query.SetLe (q r : Query ι) : Prop :=
  ∀ {D : Type} [Fintype D] (db : DB ι D), IsSet db → q.eval db ≤ r.eval db

theorem query_bag_iff (P N : List (Finset ι)) :
    (queryA P N).BagLe (queryB P N) ↔ BagHolds P N := by
  simp only [Query.BagLe, evalA, evalB, BagHolds]

theorem query_set_iff (P N : List (Finset ι)) :
    (queryA P N).SetLe (queryB P N) ↔ SetHolds P N := by
  simp only [Query.SetLe, evalA, evalB, SetHolds]

def clean (P : List (Finset ι)) : List (Finset ι) :=
  P.filter (fun S => decide (0 < S.card))

omit [Fintype ι] [DecidableEq ι] in
theorem clean_pos (P : List (Finset ι)) : ∀ S ∈ clean P, S.Nonempty := by
  intro S h
  exact Finset.card_pos.mp (of_decide_eq_true (List.mem_filter.mp h).2)

omit [Fintype ι] [DecidableEq ι] in
theorem score_clean {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : ι → Obs Ω)
    (P N : List (Finset ι)) :
    score μ v (clean P) N = score μ v P N := by
  suffices he : part μ.H v (clean P) = part μ.H v P by rw [score,score,linval,linval,he]
  induction P with
  | nil => rfl
  | cons S P ih =>
    by_cases h : 0 < S.card
    · rw [show clean (S::P) = S :: clean P by exact List.filter_cons_of_pos (decide_eq_true h)]
      simpa [part] using congrArg (fun t => μ.H (S.sup v) + t) ih
    · have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      subst S
      simpa [part,clean] using ih

def left (P N : List (Finset ι)) := queryA (clean P) N
def right (P N : List (Finset ι)) := queryB (clean P) N

theorem compiled_proper [Nonempty ι] (P N : List (Finset ι)) :
    (left P N).Proper ∧ (right P N).Proper :=
  ⟨properA _ _ (clean_pos P), properB _ _ (clean_pos P)⟩

theorem compiled_bag_of_valid (P N : List (Finset ι))
    (h : ∀ {X : Type} [Fintype X] (μ : Law X) (v : ι → Obs X), 0 ≤ score μ v P N) :
    (left P N).BagLe (right P N) := by
  apply (query_bag_iff _ _).mpr
  apply bag_of_valid
  intro X _ μ v
  rw [score_clean]
  exact h μ v

theorem compiled_not_set_of_bad (P N : List (Finset ι)) {X : Type} [Fintype X]
    [AddCommGroup X] (u : ι → Obs X) (h : score (Law.uniform X) u P N < 0)
    (hst : ∀ i x y d, Obs.rel (u i) (x+d) (y+d) ↔ Obs.rel (u i) x y) :
    ¬ (left P N).SetLe (right P N) := by
  intro he
  exact not_set_of_bad (clean P) N u (by rwa [score_clean]) hst ((query_set_iff _ _).mp he)

end Amplify.CQ
