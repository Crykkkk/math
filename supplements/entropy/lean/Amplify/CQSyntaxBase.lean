import Amplify.CQBase

/-!
Boolean conjunctive queries over the schema of `DB`.
A body is a list of atom occurrences, allowing repeated atoms and self-joins.
All variables are existentially quantified over one common finite domain.
-/
namespace Amplify.CQ

variable {ι D V W : Type}

inductive Atom (ι V : Type) where
  | full (args : ι → V)
  | aux (S : Finset ι) (args : S → V)

namespace Atom

def rename (f : V → W) : Atom ι V → Atom ι W
  | .full a => .full (f ∘ a)
  | .aux S a => .aux S (f ∘ a)

def weight (db : DB ι D) (x : V → D) : Atom ι V → ℕ
  | .full a => db.R (x ∘ a)
  | .aux S a => db.U S (x ∘ a)

def Uses (v : V) : Atom ι V → Prop
  | .full a => ∃ i, a i = v
  | .aux _ a => ∃ i, a i = v

def Positive : Atom ι V → Prop
  | .full _ => Nonempty ι
  | .aux S _ => S.Nonempty

theorem weight_rename (db : DB ι D) (x : W → D) (f : V → W) (a : Atom ι V) :
    weight db x (rename f a) = weight db (x ∘ f) a := by cases a <;> rfl

theorem uses_rename (f : V → W) {v : V} {a : Atom ι V} (h : a.Uses v) :
    (a.rename f).Uses (f v) := by
  cases a <;> obtain ⟨i,rfl⟩ := h <;> exact ⟨i,rfl⟩

theorem positive_rename (f : V → W) (a : Atom ι V) :
    (a.rename f).Positive ↔ a.Positive := by cases a <;> rfl

end Atom

structure Query (ι : Type) where
  Var : Type
  finite : Fintype Var
  body : List (Atom ι Var)

attribute [instance] Query.finite

namespace Query
open Classical

def Safe (q : Query ι) : Prop := ∀ v, ∃ a ∈ q.body, a.Uses v

def Proper (q : Query ι) : Prop := q.Safe ∧ ∀ a ∈ q.body, a.Positive

def term (q : Query ι) (db : DB ι D) (x : q.Var → D) : ℕ :=
  (q.body.map (Atom.weight db x)).prod

noncomputable def eval (q : Query ι) [Fintype D] (db : DB ι D) : ℕ :=
  ∑ x, q.term db x

def unit (ι : Type) : Query ι :=
  ⟨Empty, inferInstance, []⟩

/-- Conjunction on disjoint variables. -/
def times (q r : Query ι) : Query ι :=
  ⟨q.Var ⊕ r.Var, inferInstance,
    q.body.map (Atom.rename Sum.inl) ++ r.body.map (Atom.rename Sum.inr)⟩

def copies (q : Query ι) : ℕ → Query ι
  | 0 => unit ι
  | k+1 => q.times (q.copies k)

theorem proper_unit (ι : Type) : (unit ι).Proper := by
  constructor
  · intro v
    exact Empty.elim v
  · intro a ha
    simp [unit] at ha

theorem proper_times {q r : Query ι} (hq : q.Proper) (hr : r.Proper) :
    (q.times r).Proper := by
  constructor
  · intro v
    change q.Var ⊕ r.Var at v
    rcases v with v | v
    · obtain ⟨a,ha,hu⟩ := hq.1 v
      exact ⟨a.rename Sum.inl, List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩),
        Atom.uses_rename _ hu⟩
    · obtain ⟨a,ha,hu⟩ := hr.1 v
      exact ⟨a.rename Sum.inr, List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩),
        Atom.uses_rename _ hu⟩
  · intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact (Atom.positive_rename _ _).mpr (hq.2 u hu)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact (Atom.positive_rename _ _).mpr (hr.2 u hu)

theorem proper_copies {q : Query ι} (hq : q.Proper) (k : ℕ) :
    (q.copies k).Proper := by
  induction k with
  | zero => exact proper_unit _
  | succ k ih => exact proper_times hq ih

theorem term_times (q r : Query ι) (db : DB ι D) (x : q.Var ⊕ r.Var → D) :
    (q.times r).term db x =
      q.term db (x ∘ Sum.inl) * r.term db (x ∘ Sum.inr) := by
  simp only [term, times, List.map_append, List.map_map, List.prod_append,
    Function.comp_def, Atom.weight_rename]

variable [Fintype D]

theorem eval_unit (db : DB ι D) : (unit ι).eval db = 1 := by
  change (∑ _ : Empty → D, (1:ℕ)) = 1
  simp

theorem eval_times (q r : Query ι) (db : DB ι D) :
    (q.times r).eval db = q.eval db * r.eval db := by
  let e : (q.Var → D) × (r.Var → D) ≃ ((q.times r).Var → D) :=
    (Equiv.sumArrowEquivProdArrow q.Var r.Var D).symm
  unfold eval
  rw [← e.sum_comp ((q.times r).term db), Fintype.sum_prod_type]
  simp only [term_times]
  change (∑ x, ∑ y, q.term db x * r.term db y) = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

theorem eval_copies (q : Query ι) (k : ℕ) (db : DB ι D) :
    (q.copies k).eval db = (q.eval db)^k := by
  induction k with
  | zero => simp [copies,eval_unit]
  | succ k ih => rw [copies,eval_times,ih,pow_succ']

end Query
end Amplify.CQ
