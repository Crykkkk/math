import Amplify.Shannon
import Amplify.Score

/-!
Elementary tests and signed expansion into joint-entropy terms.
The syntax consists of finite lists of finite subsets. `across` uses
`Finset.toList` for an arbitrary ordering of a finite enumeration. Every
ordering gives the same tests and the same value. No test depends on a law.
-/
noncomputable section
namespace Amplify.Compiler
open Classical

variable {ι L α : Type} [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {v : ι → L} {ε : ℝ}

/-- Conditional entropy, mutual information, or total correlation of three frames. -/
inductive Test (ι : Type) where
  | fd (x y : Finset ι)
  | indep (x y : Finset ι)
  | triple (x y z : Finset ι)

open Test

def positive : Test ι → List (Finset ι)
  | fd x y => [x ∪ y]
  | indep x y => [x,y]
  | triple x y z => [x,y,z]

def negative : Test ι → List (Finset ι)
  | fd _ y => [y]
  | indep x y => [x ∪ y]
  | triple x y z => [x ∪ y ∪ z]

def value (H : L → ℝ) (v : ι → L) (t : Test ι) : ℝ :=
  linval H v (positive t) (negative t)

theorem value_fd (H : L → ℝ) (v : ι → L) (x y : Finset ι) :
    value H v (fd x y) = condH H (x.sup v) (y.sup v) := by
  simp [value, linval, positive, negative, part, condH, Finset.sup_union]

theorem value_mutual (H : L → ℝ) (v : ι → L) (x y : Finset ι) :
    value H v (indep x y) = mi H (x.sup v) (y.sup v) := by
  simp [value, linval, positive, negative, part, mi, Finset.sup_union]

theorem value_triple (H : L → ℝ) (v : ι → L) (x y z : Finset ι) :
    value H v (triple x y z) =
      H (x.sup v) + H (y.sup v) + H (z.sup v) - H (x.sup v ⊔ y.sup v ⊔ z.sup v) := by
  simp [value, linval, positive, negative, part, Finset.sup_union, add_assoc, sup_assoc]

theorem value_nonneg (sh : Shannon H) (v : ι → L) (t : Test ι) : 0 ≤ value H v t := by
  cases t with
  | fd x y => rw [value_fd]; exact sh.condH_nonneg _ _
  | indep x y => rw [value_mutual]; exact sh.mi_nonneg _ _
  | triple x y z =>
    rw [value_triple]
    exact sub_nonneg.mpr ((sh.subadd _ _).trans (add_le_add (sh.subadd _ _) le_rfl))

def total (H : L → ℝ) (v : ι → L) (l : List (Test ι)) : ℝ := (l.map (value H v)).sum

def covered (H : L → ℝ) (v : ι → L) (ε : ℝ) (l : List (Test ι)) : Prop :=
  ∀ t ∈ l, value H v t ≤ ε

def across [Fintype α] (l : α → List (Test ι)) : List (Test ι) :=
  Finset.univ.toList.flatMap l

def onStep (x : Option α) (l : α → List (Test ι)) : List (Test ι) :=
  match x with
  | some a => l a
  | none => []

theorem covered_nil : covered H v ε [] := by simp [covered]

theorem covered_single (t : Test ι) : covered H v ε [t] ↔ value H v t ≤ ε := by
  simp [covered]

theorem covered_append (l r : List (Test ι)) :
    covered H v ε (l ++ r) ↔ covered H v ε l ∧ covered H v ε r :=
  List.forall_mem_append

theorem covered_cons (t : Test ι) (l : List (Test ι)) :
    covered H v ε (t::l) ↔ value H v t ≤ ε ∧ covered H v ε l :=
  List.forall_mem_cons

theorem covered_across [Fintype α] (l : α → List (Test ι)) :
    covered H v ε (across l) ↔ ∀ a, covered H v ε (l a) := by
  simp only [covered, across, List.forall_mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    forall_true_left]

theorem covered_if (p : Prop) [Decidable p] (l : List (Test ι)) :
    covered H v ε (if p then l else []) ↔ (p → covered H v ε l) := by
  by_cases hp : p <;> simp [hp, covered_nil]

theorem covered_step (x : Option α) (l : α → List (Test ι)) :
    covered H v ε (onStep x l) ↔ ∀ a, x = some a → covered H v ε (l a) := by
  cases x <;> simp [onStep, covered_nil]

theorem total_cons (H : L → ℝ) (v : ι → L) (t : Test ι) (l : List (Test ι)) :
    total H v (t::l) = value H v t + total H v l := by simp [total]

theorem total_nonneg (sh : Shannon H) (v : ι → L) (l : List (Test ι)) :
    0 ≤ total H v l := by
  induction l with
  | nil => simp [total]
  | cons t l ih => rw [total_cons]; exact add_nonneg (value_nonneg sh v t) ih

theorem covered_total (sh : Shannon H) (v : ι → L) (l : List (Test ι)) :
    covered H v (total H v l) l := by
  induction l with
  | nil => exact covered_nil
  | cons t l ih =>
    rw [covered_cons, total_cons]
    exact ⟨le_add_of_nonneg_right (total_nonneg sh v l),
      fun k hk => (ih k hk).trans (le_add_of_nonneg_left (value_nonneg sh v t))⟩

theorem total_zero (sh : Shannon H) {l : List (Test ι)} (h : covered H v 0 l) :
    total H v l = 0 := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    rw [covered_cons] at h
    rw [total_cons, ih h.2, add_zero]
    exact le_antisymm h.1 (value_nonneg sh v t)

theorem part_append (H : L → ℝ) (v : ι → L) (l r : List (Finset ι)) :
    part H v (l ++ r) = part H v l + part H v r := by simp [part]

theorem expand (H : L → ℝ) (v : ι → L) (l : List (Test ι)) :
    linval H v (l.flatMap positive) (l.flatMap negative) = total H v l := by
  induction l with
  | nil => simp [linval, part, total]
  | cons t l ih =>
    rw [total_cons, ← ih, List.flatMap_cons, List.flatMap_cons]
    unfold value linval
    rw [part_append, part_append]
    ring

def repeatTerms (n : ℕ) (l : List (Finset ι)) : List (Finset ι) :=
  (List.replicate n l).flatten

theorem part_repeat (H : L → ℝ) (v : ι → L) (l : List (Finset ι)) (n : ℕ) :
    part H v (repeatTerms n l) = (n:ℝ) * part H v l := by
  unfold repeatTerms
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, part_append, ih, Nat.cast_succ]
    ring

theorem expand_sub (H : L → ℝ) (v : ι → L) (l r : List (Test ι)) (n : ℕ) :
    linval H v (repeatTerms n (l.flatMap positive) ++ r.flatMap negative)
      (repeatTerms n (l.flatMap negative) ++ r.flatMap positive) =
      (n:ℝ) * total H v l - total H v r := by
  rw [← expand H v l, ← expand H v r]
  unfold linval
  rw [part_append, part_append, part_repeat, part_repeat]
  ring

end Amplify.Compiler
