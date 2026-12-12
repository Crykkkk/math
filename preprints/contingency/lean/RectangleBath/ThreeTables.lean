import RectangleBath.Slices
import Mathlib.Tactic.FinCases

/-! The three-row table and its row-complement slices. The only additional
hypothesis of factor is the local comparison certificate of ThreeRows. -/
noncomputable section
namespace RectangleBath.Three
open Finset
variable {n : ℕ} {c : Fin n → ℕ} {r : R → ℕ}

abbrev Table (c : Fin n → ℕ) (r : R → ℕ) :=
  {v : ∀ i : R, Two.Table c (r i) // ∀ j,
    Two.X (v 0) j + Two.X (v 1) j + Two.X (v 2) j = c j}
def row (i : R) (x : Table c r) := Two.X (x.val i)
def distance (i : R) (x y : Table c r) := Two.d (x.val i) (y.val i)
def rectangle (i : R) (p : Two.Pair n) (x : Table c r) :=
  (row i x, Two.seen p (x.val (i+1)))

lemma rot (i : R) (f : R → ℕ) : f i + f (i+1) + f (i+2) = f 0 + f 1 + f 2 := by
  fin_cases i
  · rfl
  · change f 1 + f 2 + f 0 = _
    omega
  · change f 2 + f 0 + f 1 = _
    omega

lemma cases3 : ∀ i k : R, k = i ∨ k = i+1 ∨ k = i+2 := by decide
lemma distinct : ∀ i : R, i+1 ≠ i ∧ i+2 ≠ i ∧ i+2 ≠ i+1 := by decide

lemma col (i : R) (x : Table c r) (j : Fin n) :
    row i x j + row (i+1) x j + row (i+2) x j = c j :=
  (rot i (fun k => row k x j)).trans (x.property j)

def caps (i : R) (x : Table c r) (j : Fin n) := c j - row i x j
lemma remain (i : R) (x : Table c r) (j : Fin n) :
    caps i x j = row (i+1) x j + row (i+2) x j := by
  have := col i x j
  unfold caps
  omega

lemma determined (i : R) (x y : Table c r) (a : row i x = row i y)
    (b : row (i+1) x = row (i+1) y) : x = y := by
  apply Subtype.ext
  funext k
  apply Two.state_eq
  intro j
  change row k x j = row k y j
  rcases cases3 i k with e|e|e
  · rw [e,a]
  · rw [e,b]
  · rw [e]
    have s := col i x j
    rw [a,b] at s
    have t := col i y j
    omega

lemma remaining_sum (i : R) (x : Table c r) (P : Two.Table c (r i)) :
    (∑ j, (c j - Two.X P j)) = r (i+1) + r (i+2) := by
  have hs : (∑ j, (Two.X P j + (c j - Two.X P j))) =
      ∑ j, (row i x j + row (i+1) x j + row (i+2) x j) :=
    sum_congr rfl fun j _ => (Nat.add_sub_of_le (Two.bound P j)).trans (col i x j).symm
  simp only [sum_add_distrib,row,Two.total,add_assoc] at hs
  exact Nat.add_left_cancel hs

lemma make (i : R) (x : Table c r) (P : Two.Table c (r i))
    (z : Two.Table (fun j => c j - Two.X P j) (r (i+1))) :
    ∃ y : Table c r, row i y = Two.X P ∧ row (i+1) y = Two.X z := by
  let u := i+1
  let v := i+2
  obtain ⟨hui,hvi,hvu⟩ := distinct i
  let a := Two.X z
  let b := fun j => (c j - Two.X P j) - a j
  have parts (j) : a j + b j = (c j - Two.X P j) := Nat.add_sub_of_le (Two.bound z j)
  have capacity (j) : (c j - Two.X P j) ≤ c j := Nat.sub_le _ _
  have hs : (∑ j, b j) = r v := by
    have h : (∑ j, (a j + b j)) = ∑ j, (c j - Two.X P j) :=
      sum_congr rfl fun j _ => parts j
    rw [sum_add_distrib,remaining_sum i x P] at h
    change (∑ j, Two.X z j) + _ = _ at h
    rw [Two.total] at h
    exact Nat.add_left_cancel h
  let F := fun (k : R) (j : Fin n) => if k = i then Two.X P j else if k = u then a j else b j
  have fi : F i = Two.X P := by funext j; simp [F]
  have fu : F u = a := by funext j; simp [F,u,hui]
  have fv : F v = b := by funext j; simp [F,v,u,hvi,hvu]
  have sums (k) : ∑ j, F k j = r k := by
    rcases cases3 i k with e|e|e
    · rw [e,fi]; exact Two.total _
    · change k = u at e
      rw [e,fu]; exact Two.total _
    · change k = v at e
      rw [e,fv]; exact hs
  have good (k j) : F k j < c j+1 := by
    have := parts j
    have := capacity j
    rcases cases3 i k with e|e|e
    · rw [e,fi]
      exact Nat.lt_succ_of_le (Two.bound _ _)
    · change k = u at e
      rw [e,fu]; omega
    · change k = v at e
      rw [e,fv]; omega
  let V := fun k => (⟨fun j => ⟨F k j,good k j⟩,sums k⟩ : Two.Table c (r k))
  have hc (j) : F 0 j + F 1 j + F 2 j = c j := by
    rw [← rot i (fun k => F k j)]
    change F i j + F u j + F v j = _
    rw [fi,fu,fv,add_assoc,parts,Nat.add_sub_of_le (Two.bound P j)]
  exact ⟨⟨V,hc⟩,fi,fu⟩

lemma completion (i : R) (x : Table c r) (z : Two.Table (caps i x) (r (i+1))) :
    ∃ y : Table c r, row i y = row i x ∧ row (i+1) y = Two.X z :=
  make i x (x.val i) z

def slice (i : R) (x : Table c r) : Slice (row i) (rectangle i) x := by
  choose E h using completion i x
  refine ⟨caps i x,r (i+1),E,?_,?_,?_,?_⟩
  · intro s t e
    have hst := (h s).2.symm.trans ((congrArg (row (i+1)) e).trans (h t).2)
    exact Two.state_eq (fun j => congrFun hst j)
  · intro y
    constructor
    · intro e
      have bound (j) : row (i+1) y j < caps i x j + 1 := by
        have hc := col i y j
        rw [e] at hc
        unfold caps
        omega
      let z : Two.Table (caps i x) (r (i+1)) := ⟨fun j => ⟨_,bound j⟩,Two.total (y.val (i+1))⟩
      exact ⟨z,determined i (E z) y ((h z).1.trans e.symm) (h z).2⟩
    · rintro ⟨z,rfl⟩
      exact (h z).1
  · intro p y z e
    exact congrArg Prod.fst e
  · intro p s t
    have out (z) : Two.seen p ((E z).val (i+1)) = Two.seen p z := by
      funext j
      have e := congrFun (h z).2 j
      unfold row at e
      simp only [Two.seen,Two.out,e]
    simp only [rectangle,(h s).1,(h t).1, out, Prod.mk.injEq,true_and]

theorem factor [Nonempty (Table c r)] (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (cmp : Comparison (row (c := c) (r := r)) distance a)
    {f : Table c r → ℝ} (hf : ∀ x, 0 ≤ f x) :
    a/6 * Ent f ≤ ∑ i, ∑ p, (Ent f - Ent (cond (rectangle i p) f)) := by
  refine three_rectangles row distance rectangle hn slice ha ha' ?_ cmp hf
  intro i x y he
  exact congrArg Two.X (Two.zero he)

end RectangleBath.Three
