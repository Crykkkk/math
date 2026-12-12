import Amplify.Base

/-! Seven colors are the edges of a rigid tree with arms of lengths 1, 2
and 4. Color t is adjacent to the six vertices other than the two ends of t.
There are three disjoint edges, so any two vertices miss some edge. -/
namespace Amplify.Graph.Anchor

abbrev K := Fin 8
abbrev Tag := Fin 7
abbrev I := Fin 5

def ends (t : Tag) : K × K :=
  match t.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (2,3)
  | 3 => (0,4)
  | 4 => (4,5)
  | 5 => (5,6)
  | _ => (6,7)

def L (t : Tag) := (ends t).1
def R (t : Tag) := (ends t).2
def link (t : Tag) (i : K) := i ≠ L t ∧ i ≠ R t

instance (t : Tag) (i : K) : Decidable (link t i) := by unfold link; infer_instance

theorem lr : ∀ t : Tag, L t ≠ R t := by decide
theorem miss : ∀ i j : K, ∃ t, link t i ∧ link t j := by decide
theorem tag_eq : ∀ t u : Tag, (∀ i, link t i → link u i) → t = u := by decide

def edge (x y : K) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 4)) ∨
  (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 4)) ∨
  (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
  (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4) ∨
  (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 5) ∨
  (x = 6 ∧ y = 7) ∨ (x = 7 ∧ y = 6)

instance (x y : K) : Decidable (edge x y) := by unfold edge; infer_instance

theorem pair_edge : ∀ t, edge (L t) (R t) ∧ edge (R t) (L t) := by decide

theorem restrict_pair {p : K → K} (hp : Function.Injective p) {t u : Tag}
    (h : ∀ i, link t i → link u (p i)) : edge (p (L t)) (p (R t)) := by
  have a (z : K) (hz : ¬ link u z) : p (L t) = z ∨ p (R t) = z := by
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hp z
    by_cases hi : i = L t
    · exact Or.inl (congrArg p hi.symm)
    by_cases hj : i = R t
    · exact Or.inr (congrArg p hj.symm)
    exact (hz (h i ⟨hi,hj⟩)).elim
  rcases a (L u) (fun h => h.1 rfl) with e|e <;>
    rcases a (R u) (fun h => h.2 rfl) with f|f
  · exact (lr _ (e.symm.trans f)).elim
  · rw [e,f]; exact (pair_edge _).1
  · rw [f,e]; exact (pair_edge _).2
  · exact (lr _ (e.symm.trans f)).elim

private theorem branch (w x y z : K) (a : edge w x) (b : edge w y) (c : edge w z)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) : w = 0 := by
  fin_cases w <;> simp [edge] at * <;> grind

theorem rigid (p : K → K) (hp : Function.Injective p)
    (h : ∀ t, edge (p (L t)) (p (R t))) : ∀ i, p i = i := by
  have e01 : edge (p 0) (p 1) := h 0
  have e02 : edge (p 0) (p 2) := h 1
  have e23 : edge (p 2) (p 3) := h 2
  have e04 : edge (p 0) (p 4) := h 3
  have e45 : edge (p 4) (p 5) := h 4
  have e56 : edge (p 5) (p 6) := h 5
  have e67 : edge (p 6) (p 7) := h 6
  have diff {i j : K} (h : i ≠ j) : p i ≠ p j := fun e => h (hp e)
  have z := branch _ _ _ _ e01 e02 e04 (diff (by decide)) (diff (by decide)) (diff (by decide))
  rw [z] at e01 e02 e04
  have p3 := diff (i:=3) (j:=0) (by decide)
  have p5 := diff (i:=5) (j:=0) (by decide)
  have p6 := diff (i:=6) (j:=4) (by decide)
  rw [z] at p3 p5
  have q4 : p 4 = 4 := by
    simp [edge] at e04
    rcases e04 with a|a|a
    · simp [edge,a,p5] at e45
    · simp [edge,a,p5] at e45
      simp [edge,e45] at e56
      exact (p6 (e56.trans a.symm)).elim
    · exact a
  have q2 : p 2 = 2 := by
    have ne := diff (i:=2) (j:=4) (by decide)
    simp [edge] at e02
    unfold edge at e23
    grind
  have q1 : p 1 = 1 := by
    have ne := diff (i:=1) (j:=4) (by decide)
    have nf := diff (i:=1) (j:=2) (by decide)
    simp [edge] at e01
    grind
  have q3 : p 3 = 3 := by simp [edge,q2] at e23; grind
  have q5 : p 5 = 5 := by simp [edge,q4] at e45; grind
  have q6 : p 6 = 6 := by simp [edge,q5] at e56; grind
  have q7 : p 7 = 7 := by
    have ne := diff (i:=7) (j:=5) (by decide)
    simp [edge,q6] at e67
    grind
  intro i
  fin_cases i <;> assumption

def cyc (i j : I) := (i.val+1)%5 = j.val ∨ (j.val+1)%5 = i.val

instance (i j : I) : Decidable (cyc i j) := by unfold cyc; infer_instance

theorem cyc_symm {i j : I} (h : cyc i j) : cyc j i := Or.symm h
theorem cyc_loop : ∀ i, ¬ cyc i i := by decide
theorem cyc_tri : ∀ i j k, cyc i j → cyc i k → ¬ cyc j k := by decide

theorem cyc_odd {T : Type} (f : I → T) (a b : T) (h : ∀ i, f i = a ∨ f i = b)
    (e : ∀ i j, cyc i j → f i ≠ f j) : False := by
  have e0 := e 0 1 (by decide)
  have e1 := e 1 2 (by decide)
  have e2 := e 2 3 (by decide)
  have e3 := e 3 4 (by decide)
  have e4 := e 4 0 (by decide)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  grind

theorem cyc_prop (P : I → Prop) (h : ∀ i j, cyc i j → P i → P j) (z : P 0) :
    ∀ i, P i := by
  have a := h 0 1 (by decide) z
  have b := h 1 2 (by decide) a
  have c := h 2 3 (by decide) b
  have d := h 3 4 (by decide) c
  intro i
  fin_cases i <;> assumption

end Amplify.Graph.Anchor
