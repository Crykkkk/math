import Amplify.IndexCode

/-! Derandomization of local guesses, including arbitrary null side symbols. -/
noncomputable section
namespace Amplify.Index
open Classical

variable {X Y A V : Type}

def classSum (S : Finset X) (v : X → A) (w : X → ℝ) (a : A) :=
  ∑ x ∈ S with v x = a, w x

theorem factor_class [Fintype A] (S : Finset X) (v : X → A) (w : X → ℝ)
    (p : A → ℝ) :
    (∑ x ∈ S, p (v x) * w x) = ∑ a : A, p a * classSum S v w a := by
  rw [← Finset.sum_fiberwise S v]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [classSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem best_class [Fintype A] [Nonempty A] (S : Finset X) (v : X → A)
    (w : X → ℝ) (wn : ∀ x, 0 ≤ w x)
    (p : A → ℝ) (pn : ∀ a, 0 ≤ p a) (ps : ∑ a, p a ≤ 1) :
    ∃ a, (∑ x ∈ S, p (v x) * w x) ≤ classSum S v w a := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (classSum S v w) Finset.univ_nonempty
  refine ⟨a,?_⟩
  rw [factor_class]
  have nw : 0 ≤ classSum S v w a := Finset.sum_nonneg fun x _ => wn x
  calc
    _ ≤ ∑ b, p b * classSum S v w a :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (ha b hb) (pn _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right ps nw).trans_eq (one_mul _)

theorem choose_guess [Fintype A] [Nonempty A] [Fintype Y]
    (S : Finset X) (u : X → Y) (v : X → A)
    (w : X → ℝ) (wn : ∀ x, 0 ≤ w x)
    (p : Y → A → ℝ) (pn : ∀ y a, 0 ≤ p y a) (ps : ∀ y, ∑ a, p y a ≤ 1) :
    ∃ f : Y → A, (∑ x ∈ S, p (u x) (v x) * w x) ≤
      ∑ x ∈ S with v x = f (u x), w x := by
  choose f hf using fun y =>
    best_class (S.filter fun x => u x = y) v w wn (p y) (pn y) (ps y)
  refine ⟨f,?_⟩
  rw [← Finset.sum_fiberwise S u, ← Finset.sum_fiberwise (S.filter _) u w]
  refine Finset.sum_le_sum fun y _ => ?_
  have he : ((S.filter fun x => v x = f (u x)).filter fun x => u x = y) =
      ((S.filter fun x => u x = y).filter fun x => v x = f y) := by
    ext x
    simp only [Finset.mem_filter]
    by_cases h : u x = y <;> simp [h]
  rw [he]
  refine le_trans (le_of_eq ?_) (hf y)
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

variable [Fintype A] [Nonempty A] (G : Graph V)

theorem prune (p : ∀ i, (↥(G i) → A) → A → ℝ)
    (pn : ∀ i y a, 0 ≤ p i y a) (ps : ∀ i y, ∑ a, p i y a ≤ 1)
    (T : Finset V) (S : Finset (V → A)) :
    ∃ R ⊆ S, (∀ x ∈ R, ∀ y ∈ R, ∀ i ∈ T,
        CQ.proj (G i) x = CQ.proj (G i) y → x i = y i) ∧
      (∑ x ∈ S, ∏ i ∈ T, p i (CQ.proj (G i) x) (x i)) ≤ (R.card : ℝ) := by
  induction T using Finset.induction_on generalizing S with
  | empty => exact ⟨S,Finset.Subset.refl _,by simp,by simp⟩
  | @insert i T hi ih =>
    let w : (V → A) → ℝ := fun x => ∏ j ∈ T, p j (CQ.proj (G j) x) (x j)
    have hn : ∀ x, 0 ≤ w x := fun _ => Finset.prod_nonneg fun _ _ => pn _ _ _
    obtain ⟨f,hf⟩ := choose_guess S (CQ.proj (G i)) (fun x => x i) w hn
      (p i) (pn i) (ps i)
    obtain ⟨R,hr,good,bound⟩ := ih (S.filter fun x => x i = f (CQ.proj (G i) x))
    refine ⟨R,hr.trans (Finset.filter_subset _ _), ?_, ?_⟩
    · intro x hx y hy j hj he
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (Finset.mem_filter.mp (hr hx)).2.trans ((congrArg f he).trans
          (Finset.mem_filter.mp (hr hy)).2.symm)
      · exact good x hx y hy j hj he
    · simp only [Finset.prod_insert hi]
      exact hf.trans bound

variable [Fintype V]
theorem free_prune (p : ∀ i, (↥(G i) → A) → A → ℝ)
    (pn : ∀ i y a, 0 ≤ p i y a) (ps : ∀ i y, ∑ a, p i y a ≤ 1) :
    ∃ R : Finset (V → A), Free G R ∧
      (∑ x : V → A, ∏ i, p i (CQ.proj (G i) x) (x i)) ≤ (R.card : ℝ) := by
  obtain ⟨R,_,e,b⟩ := prune G p pn ps Finset.univ Finset.univ
  exact ⟨R,fun x hx y hy i h => e x hx y hy i (Finset.mem_univ _)
    (funext fun j => h j j.property), b⟩

end Amplify.Index
