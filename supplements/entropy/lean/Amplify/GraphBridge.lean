import Amplify.GraphPlan

/-! Sandwich for a fixed menu. The four simple graphs depend only on
the menu. Arbitrary positive exponents are allowed. -/
noncomputable section
namespace Amplify.Graph.Query
open Classical CQ Spine Anchor
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem safe_times {a b : CQ.Query ι} (ha : a.Safe) (hb : b.Safe) :
    (a.times b).Safe := by
  intro x
  change a.Var ⊕ b.Var at x
  cases x with
  | inl x =>
    obtain ⟨u,hu,e⟩ := ha x
    exact ⟨u.rename Sum.inl,List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩),
      Atom.uses_rename _ e⟩
  | inr x =>
    obtain ⟨u,hu,e⟩ := hb x
    exact ⟨u.rename Sum.inr,List.mem_append_right _ (List.mem_map.mpr ⟨u,hu,rfl⟩),
      Atom.uses_rename _ e⟩

theorem block_safe (M : List (Finset ι)) : (oneBlock M).Safe :=
  fun v => ⟨_,List.mem_cons_self,⟨v,rfl⟩⟩

theorem piece_safe (M : List (Finset ι)) (p : Op ι) : (piece M p).Safe := by
  cases p with
  | idle => exact block_safe _
  | detach S =>
    exact safe_times (block_safe _) (show (oneLeaf 0 S).Safe from
      fun v => ⟨_,List.mem_cons_self,⟨v,rfl⟩⟩)
  | join S =>
    intro x
    change ι ⊕ Outside S at x
    cases x with
    | inl i =>
      exact ⟨_,List.mem_append_left _ (List.mem_map.mpr
        ⟨.full id,List.mem_cons_self,rfl⟩),⟨i,rfl⟩⟩
    | inr i =>
      exact ⟨_,List.mem_append_right _ (List.mem_map.mpr
        ⟨.full id,List.mem_cons_self,rfl⟩),⟨i.val,by simp [Rooted.fill,i.property]⟩⟩

theorem plan_safe (M : List (Finset ι)) (p : Plan ι) : (plan M p).Safe := by
  induction p with
  | nil => exact (CQ.Query.proper_unit _).1
  | cons a l ih => exact safe_times (piece_safe _ _) ih

variable [Nonempty ι] (g : Menu ι)

theorem active (p : Plan ι) (e : rows p = g.k) :
    (plan g.M p).Safe ∧ Nonempty (plan g.M p).Var := by
  refine ⟨plan_safe _ _,?_⟩
  cases p with
  | nil => exact (g.pos.ne e).elim
  | cons a l =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    have x : Nonempty (piece g.M a).Var := by
      cases a
      · exact ⟨i⟩
      · exact ⟨Sum.inl i⟩
      · exact ⟨Sum.inl i⟩
    exact ⟨Sum.inl x.some⟩

def baseQuery := (oneBlock g.M).copies g.k

theorem active_base : (baseQuery g).Safe ∧ Nonempty (baseQuery g).Var := by
  have aux (k : ℕ) : ((oneBlock g.M).copies k).Safe := by
    induction k with
    | zero => exact (CQ.Query.proper_unit _).1
    | succ k ih => exact safe_times (block_safe _) ih
  refine ⟨aux _,?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  unfold baseQuery
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero g.pos.ne'
  rw [e]
  exact ⟨Sum.inl i⟩

def profile (m n : ℕ) := Holds (diagram (baseQuery g)).raw
  (diagram (plan g.M g.A)).raw (diagram (plan g.M g.B)).raw (diagram (plan g.M g.C)).raw m n

theorem menu_bridge {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (g.Valid m n → profile g m n) ∧ (g.Bad m n → ¬ profile g m n) := by
  have e := four_iff _ _ _ _ hm hn (active_base g)
    (active g _ g.ka) (active g _ g.kb) (active g _ g.kc)
  constructor
  · intro h
    apply e.mpr
    intro Z _ d
    rw [baseQuery,CQ.Query.eval_copies,eval_oneBlock,eval_plan,eval_plan,eval_plan]
    exact g.local_count d h
  · intro h he
    obtain ⟨Z,fin,d,_,_,_,_,_,bad⟩ := g.bad_set h
    have j := e.mp he d
    rw [baseQuery,CQ.Query.eval_copies,eval_oneBlock,eval_plan,eval_plan,eval_plan] at j
    apply bad 1 (by decide)
    simpa only [one_mul] using j

end Amplify.Graph.Query
