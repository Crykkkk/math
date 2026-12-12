import Amplify.CQSyntaxBase

/-! A negative entropy occurrence attaches one fresh copy of the full
relation at the indicated positions of the root. -/
namespace Amplify.CQ
variable {ι D : Type}

abbrev Outside (S : Finset ι) := {i : ι // i ∉ S}

structure Rooted (ι : Type) where
  q : Query ι
  root : ι → q.Var

namespace Rooted

variable [deq : DecidableEq ι]

def fill (S : Finset ι) (x : ι → D) (y : Outside S → D) (i : ι) : D :=
  if hi : i ∈ S then x i else y ⟨i,hi⟩

theorem proj_fill (S : Finset ι) (x : ι → D) (y : Outside S → D) :
    proj S (fill S x y) = proj S x := by
  funext i
  simp [proj,fill,i.property]

variable [Fintype ι]

def base (ι : Type) [Fintype ι] : Rooted ι :=
  ⟨⟨ι, inferInstance, [.full id]⟩, id⟩

def step (t : Rooted ι) (S : Finset ι) : Rooted ι :=
  ⟨⟨t.q.Var ⊕ Outside S, inferInstance,
      .full (fill S (Sum.inl ∘ t.root) Sum.inr) ::
        t.q.body.map (Atom.rename Sum.inl)⟩,
    Sum.inl ∘ t.root⟩

def make : List (Finset ι) → Rooted ι
  | [] => base ι
  | S :: N => (make N).step S

theorem proper_step [Nonempty ι] (t : Rooted ι) (S : Finset ι)
    (h : t.q.Proper) : (t.step S).q.Proper := by
  constructor
  · intro v
    change t.q.Var ⊕ Outside S at v
    rcases v with v | i
    · obtain ⟨a,ha,hu⟩ := h.1 v
      exact ⟨a.rename Sum.inl, List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)),
        Atom.uses_rename _ hu⟩
    · refine ⟨_, List.mem_cons_self, ?_⟩
      exact ⟨i, by simp [fill, i.property]⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ‹Nonempty ι›
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact (Atom.positive_rename _ _).mpr (h.2 u hu)

theorem proper_make [Nonempty ι] (N : List (Finset ι)) : (make N).q.Proper := by
  induction N with
  | nil =>
    constructor
    · intro v
      exact ⟨_, List.mem_cons_self, ⟨v,rfl⟩⟩
    · intro a ha
      change a ∈ [Atom.full id] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact ‹Nonempty ι›
  | cons S N ih => exact proper_step _ _ ih

open Classical

theorem term_step (t : Rooted ι) (S : Finset ι) (db : DB ι D)
    (x : t.q.Var ⊕ Outside S → D) :
    (t.step S).q.term db x =
      db.R (fill S (x ∘ Sum.inl ∘ t.root) (x ∘ Sum.inr)) * t.q.term db (x ∘ Sum.inl) := by
  simp only [Query.term, step, List.map_cons, List.map_map, List.prod_cons,
    Function.comp_def, Atom.weight_rename]
  congr 1
  change db.R (x ∘ fill S (Sum.inl ∘ t.root) Sum.inr) = _
  congr 1
  funext i
  simp only [Function.comp_apply,fill]
  split <;> rfl

variable [Fintype D]

theorem sum_fill (S : Finset ι) (x : ι → D) (w : (ι → D) → ℕ) :
    (∑ y, w (fill S x y)) = margin (proj S) w (proj S x) := by
  have hd : deq = (fun x y : ι => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst deq
  unfold margin
  letI : DecidablePred (fun z : ι → D => proj S z = proj S x) := fun z => Classical.propDecidable _
  rw [← @Finset.sum_filter _ _ Finset.univ _ (fun z => proj S z = proj S x)
    (fun z => Classical.propDecidable _) w]
  apply Finset.sum_bij' (fun y _ => fill S x y) (fun z _ i => z i)
  · intro y _
    simp [proj_fill]
  · intro z _
    exact Finset.mem_univ _
  · intro y _
    funext i
    simp [fill,i.property]
  · intro z hz
    have he := (Finset.mem_filter.mp hz).2
    funext i
    by_cases hi : i ∈ S
    · rw [fill, dif_pos hi]
      exact (congrFun he ⟨i,hi⟩).symm
    · rw [fill, dif_neg hi]
  · intro y _
    rfl

noncomputable def weighted (t : Rooted ι) (db : DB ι D) (f : (ι → D) → ℕ) :=
  ∑ x, t.q.term db x * f (x ∘ t.root)

theorem weighted_step (t : Rooted ι) (S : Finset ι) (db : DB ι D)
    (f : (ι → D) → ℕ) :
    (t.step S).weighted db f =
      t.weighted db (fun x => margin (proj S) db.R (proj S x) * f x) := by
  let e : (t.q.Var → D) × (Outside S → D) ≃ ((t.step S).q.Var → D) :=
    (Equiv.sumArrowEquivProdArrow t.q.Var (Outside S) D).symm
  unfold weighted
  rw [← e.sum_comp (fun x => (t.step S).q.term db x * f (x ∘ (t.step S).root)),
      Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [term_step]
  change (∑ y, db.R (fill S (x ∘ t.root) y) * t.q.term db x * f (x ∘ t.root)) = _
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_fill]
  ring

theorem weighted_make (N : List (Finset ι)) (db : DB ι D) (f : (ι → D) → ℕ) :
    (make N).weighted db f = ∑ x, star db N x * f x := by
  have hd : deq = (fun x y : ι => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst deq
  induction N generalizing f with
  | nil =>
    rw [star_nil]
    change (∑ x : ι → D, (db.R x * 1) * f x) = _
    simp
  | cons S N ih =>
    rw [make, weighted_step, ih]
    apply Finset.sum_congr rfl
    intro x _
    rw [star_cons]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

theorem eval_make (N : List (Finset ι)) (db : DB ι D) :
    (make N).q.eval db = count (star db N) := by
  have he := weighted_make N db (fun _ => 1)
  simp only [weighted, mul_one] at he
  exact he

end Rooted
end Amplify.CQ
