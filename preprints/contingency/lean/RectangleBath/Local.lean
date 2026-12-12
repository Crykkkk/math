import RectangleBath.ThreeTables

/-! It suffices to prove the mass comparison for a *single* transfer
in one observed row. All intermediate row values have completions. -/
noncomputable section
namespace RectangleBath.Three
open Finset
variable {n : ℕ} {c : Fin n → ℕ} {r : R → ℕ}

lemma allocate (c : Fin n → ℕ) (s : Finset (Fin n)) (t : ℕ) (h : t ≤ ∑ j ∈ s, c j) :
    ∃ f : Fin n → ℕ, (∀ j, f j ≤ c j) ∧ (∑ j ∈ s, f j) = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [sum_empty] at h
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simpa using (Nat.eq_zero_of_le_zero h).symm⟩
  | @insert j s hn ih =>
    rw [sum_insert hn] at h
    obtain ⟨g,hg,hs⟩ := ih (t-c j) (by omega)
    let f := fun k => if k = j then min t (c j) else g k
    refine ⟨f,?_,?_⟩
    · intro k
      by_cases hk : k = j
      · subst k; simp [f]
      · simpa [f,hk] using hg k
    · have e : (∑ k ∈ s, f k) = ∑ k ∈ s, g k := by
        apply sum_congr rfl
        intro k hk
        have ne : k ≠ j := fun a => hn (a ▸ hk)
        simp [f,ne]
      rw [sum_insert hn,e,hs,show f j = min t (c j) by simp [f]]
      omega

theorem onto (i : R) (x : Table c r) (P : Two.Table c (r i)) :
    ∃ y : Table c r, y.val i = P := by
  have h : r (i+1) ≤ ∑ j, (c j - Two.X P j) := by rw [remaining_sum i x P]; omega
  obtain ⟨g,hg,hs⟩ := allocate _ _ _ h
  obtain ⟨y,hy,_⟩ := make i x P ⟨fun j => ⟨g j,Nat.lt_succ_of_le (hg j)⟩,hs⟩
  exact ⟨y, Two.state_eq fun j => congrFun hy j⟩

def Local (c : Fin n → ℕ) (r : R → ℕ) (a : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ u : R → Table c r → ℝ,
    (∀ i x y, row i x = row i y → u i x = u i y) →
    (∀ i x y, u i x - u i y ≤ L * (distance i x y : ℝ)) →
    ∀ i x y, distance i x y = 1 →
      Cert L a (rowAvg row u i x) (rowAvg row u i y) ∨
      Cert L a (rowAvg row u i y) (rowAvg row u i x)

theorem comparison {a : ℝ} (h : Local c r a) :
    Comparison (row (c := c) (r := r)) distance a := by
  intro L hL u hrow hd i
  let A := rowAvg row u i
  have pos : Pos A := cond_pos _ (fun _ => Real.exp_pos _)
  have aux (k : ℕ) (x y : Table c r) (e : distance i x y = k) : Chain L a (A x) (A y) k := by
    induction k generalizing x with
    | zero =>
      have he : row i x = row i y := congrArg Two.X (Two.zero e)
      have hv : A x = A y := cond_same _ he _
      rw [hv]
      exact Chain.same _
    | succ k ih =>
      unfold distance at e
      obtain ⟨P,hp,dd,_⟩ := Two.descend (x := x.val i) (y := y.val i) (by omega)
      obtain ⟨z,hz⟩ := onto i x P
      have e₁ : distance i x z = 1 := by rw [distance,hz,hp]
      have e₂ : distance i z y = k := by rw [distance,hz]; omega
      have h₁ : Chain L a (A x) (A z) 1 := by
        rcases h L hL u hrow hd i x z e₁ with cert | cert
        · exact Chain.unit (pos x) (pos z) cert
        · exact Chain.flip (Chain.unit (pos z) (pos x) cert)
      simpa only [Nat.add_comm 1 k] using Chain.join h₁ (ih z e₂)
  exact fun x y => aux _ x y rfl

/-- Three-row entropy inequality with one local hypothesis, stated entirely
on the table space. The sum ranges over all three pairs of rows and every
unordered pair of columns. -/
theorem entropy [Nonempty (Table c r)] (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (loc : Local c r a)
    {f : Table c r → ℝ} (hf : ∀ x, 0 ≤ f x) :
    a/6 * Ent f ≤ ∑ i, ∑ p, (Ent f - Ent (cond (rectangle i p) f)) :=
  factor hn ha ha' (comparison loc) hf
end RectangleBath.Three
