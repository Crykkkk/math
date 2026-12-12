import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Quantum enumerator algebra

Homogeneous weight forms with arbitrary real coefficients, their two
transforms, and interpolation of a feasible real LP to a smaller dimension.
The analytic upper bound and the existence of shortenable input enumerators
are separate questions.
-/

noncomputable section

namespace QuantumLP

abbrev Weights := ℕ → ℝ

def form (n : ℕ) (A : Weights) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), A i * x^(n-i) * y^i

def mx (x y : ℝ) := (x + 3*y)/2
def my (x y : ℝ) := (x - y)/2

def mac (n : ℕ) (A : Weights) (x y : ℝ) := form n A (mx x y) (my x y)
def shadow (n : ℕ) (A : Weights) (x y : ℝ) := form n A (mx x y) (-my x y)

def combine (u v : ℝ) (A B : Weights) : Weights := fun i => u*A i + v*B i
def gap (A B : Weights) : Weights := fun i => B i - A i
def twist (n : ℕ) (A : Weights) : Weights := fun i => (-1 : ℝ)^(n+i)*A i

variable {n : ℕ} {A B S Q Z : Weights} {K : ℝ}

theorem form_combine (n : ℕ) (u v : ℝ) (A B : Weights) (x y : ℝ) :
    form n (combine u v A B) x y = u*form n A x y + v*form n B x y := by
  simp only [form, combine, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem form_gap (n : ℕ) (A B : Weights) (x y : ℝ) :
    form n (gap A B) x y = form n B x y - form n A x y := by
  simp only [form, gap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem form_twist (n : ℕ) (A : Weights) (x y : ℝ) :
    form n (twist n A) x y = (-1 : ℝ)^n*form n A x (-y) := by
  simp only [form, twist, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add, neg_eq_neg_one_mul y, mul_pow]
  ring

theorem form_neg (n : ℕ) (A : Weights) (x y : ℝ) :
    form n A (-x) (-y) = (-1 : ℝ)^n*form n A x y := by
  simp only [form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have e : (-1 : ℝ)^(n-i)*(-1 : ℝ)^i = (-1 : ℝ)^n := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul y, mul_pow, mul_pow, ← e]
  ring

private def ordinary (n : ℕ) (A : Weights) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n+1), Polynomial.monomial i (A i)

private theorem ordinary_coeff (n : ℕ) (A : Weights) {i : ℕ} (hi : i ≤ n) :
    (ordinary n A).coeff i = A i := by
  have mem : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  simp [ordinary, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, mem]

theorem form_ext (h : ∀ x y, form n A x y = form n B x y) {i : ℕ}
    (hi : i ≤ n) : A i = B i := by
  have p : ordinary n A = ordinary n B := by
    apply Polynomial.funext
    intro y
    simpa [ordinary, Polynomial.eval_finset_sum, Polynomial.eval_monomial, form] using h 1 y
  rw [← ordinary_coeff n A hi, ← ordinary_coeff n B hi, p]

structure Feasible (n : ℕ) (K : ℝ) (A B S : Weights) : Prop where
  dim : 1 < K
  originA : A 0 = 1
  originB : B 0 = 1
  posA : ∀ i, i ≤ n → 0 ≤ A i
  ge : ∀ i, i ≤ n → A i ≤ B i
  posS : ∀ i, i ≤ n → 0 ≤ S i
  dual : ∀ x y, form n B x y = K * mac n A x y
  spin : ∀ x y, form n S x y = shadow n A x y

namespace Feasible

variable (h : Feasible n K A B S)
include h

theorem mac_B (x y : ℝ) : mac n B x y = K*form n A x y := by
  unfold mac
  rw [h.dual]
  unfold mac
  rw [show mx (mx x y) (my x y) = x by unfold mx my; ring,
      show my (mx x y) (my x y) = y by unfold mx my; ring]

theorem shadow_B (x y : ℝ) : shadow n B x y = K*form n (twist n S) x y := by
  unfold shadow
  rw [h.dual, form_twist, h.spin]
  unfold mac shadow
  rw [← form_neg]
  congr 2 <;> unfold mx my <;> ring

/-- Explicit coefficients of the ordinary and shadow transforms of B-A. -/
theorem transforms (x y : ℝ) :
    mac n (gap A B) x y = form n (combine K (-(1/K)) A B) x y ∧
    shadow n (gap A B) x y = form n (combine K (-1) (twist n S) S) x y := by
  have hK : K ≠ 0 := by linarith [h.dim]
  constructor
  · change form n (gap A B) _ _ = _
    rw [form_gap, form_combine]
    change mac n B x y - mac n A x y = _
    rw [h.mac_B, h.dual]
    field_simp
    ring
  · change form n (gap A B) _ _ = _
    rw [form_gap, form_combine]
    change shadow n B x y - shadow n A x y = _
    rw [h.shadow_B, ← h.spin]
    ring

theorem nonzero : ∃ i, i ≤ n ∧ gap A B i ≠ 0 := by
  by_contra! he
  have eqn : ∀ x y, form n (gap A B) x y = 0 := by
    intro x y
    apply Finset.sum_eq_zero
    intro i hi
    rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    ring
  have e : ∀ x y, form n (combine K (-(1/K)) A B) x y = form n (gap A B) x y := by
    intro x y
    rw [← (h.transforms x y).1, eqn]
    exact eqn _ _
  have c := form_ext e (Nat.zero_le n)
  simp only [combine, gap, h.originA, h.originB, mul_one, sub_self] at c
  have hK : K ≠ 0 := by linarith [h.dim]
  field_simp at c
  nlinarith [h.dim]

/-- All sign constraints in (1), for arbitrary transformed coefficient arrays. -/
theorem signs
    (hq : ∀ x y, form n Q x y = mac n (gap A B) x y)
    (hz : ∀ x y, form n Z x y = shadow n (gap A B) x y)
    {i : ℕ} (hi : i ≤ n) :
    0 ≤ gap A B i ∧ 0 ≤ Q i + gap A B i/K ∧
    (gap A B i = 0 → 0 ≤ Q i) ∧ (-1 : ℝ)^(n+i)*Z i = |Z i| := by
  have q := form_ext (fun x y => (hq x y).trans (h.transforms x y).1) hi
  have z := form_ext (fun x y => (hz x y).trans (h.transforms x y).2) hi
  have hK : 0 < K := by linarith [h.dim]
  have qpos : 0 ≤ Q i + gap A B i/K := by
    rw [q]
    unfold combine gap
    have e : K*A i + -(1/K)*B i + (B i-A i)/K = (K^2-1)*A i/K := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (mul_nonneg (by nlinarith [h.dim]) (h.posA i hi)) hK.le
  refine ⟨sub_nonneg.mpr (h.ge i hi), qpos, ?_, ?_⟩
  · intro e
    simpa [e] using qpos
  · rw [z]
    unfold combine twist
    rcases neg_one_pow_eq_or ℝ (n+i) with e | e
    · rw [e, one_mul, one_mul, neg_one_mul, ← sub_eq_add_neg]
      exact (abs_of_nonneg (by nlinarith [h.dim, h.posS i hi])).symm
    · rw [e, neg_one_mul, neg_one_mul]
      exact (abs_of_nonpos (by nlinarith [h.posS i hi, mul_nonneg hK.le (h.posS i hi)])).symm

end Feasible

/-! ## Dimension interpolation -/

def mixing (D K : ℝ) := (D-K)/(K*(D^2-1))
def ratio (D K : ℝ) := D*(K^2-1)/(K*(D^2-1))

def mixA (D K : ℝ) (A B : Weights) :=
  combine (1-mixing D K) (mixing D K) A B
def mixB (D K : ℝ) (A B : Weights) :=
  combine (K*mixing D K*D) (K*(1-mixing D K)/D) A B
def mixS (n : ℕ) (D K : ℝ) (S : Weights) :=
  combine (1-mixing D K) (mixing D K*D) S (twist n S)

variable {D : ℝ}

theorem mixing_bounds (hk : 1 < K) (hd : K ≤ D) :
    0 ≤ mixing D K ∧ (1+D)*mixing D K ≤ 1 ∧ 0 < ratio D K := by
  have hp : 0 < K := by linarith
  have hD : 0 < D := by linarith
  have h1 : 0 < D^2-1 := by nlinarith
  have h2 : 0 < K^2-1 := by nlinarith
  have den := mul_pos hp h1
  unfold mixing ratio
  refine ⟨div_nonneg (sub_nonneg.mpr hd) den.le, ?_, div_pos (mul_pos hD h2) den⟩
  rw [← mul_div_assoc, div_le_iff₀ den]
  nlinarith [mul_pos (mul_pos hD (show 0 < D+1 by linarith)) (sub_pos.mpr hk)]

theorem mix_identities (hk : 1 < K) (hd : K ≤ D) :
    K*mixing D K*D + K*(1-mixing D K)/D = 1 ∧
    K*(1-mixing D K)/D - mixing D K = ratio D K := by
  have hK : K ≠ 0 := by linarith
  have hD : D ≠ 0 := by linarith
  have h1 : D^2-1 ≠ 0 := by nlinarith
  unfold mixing ratio
  constructor <;> field_simp <;> ring

theorem mix_gap (hk : 1 < K) (hd : K ≤ D) (A B : Weights) (i : ℕ) :
    gap (mixA D K A B) (mixB D K A B) i = ratio D K * gap A B i := by
  obtain ⟨a,b⟩ := mix_identities hk hd
  unfold gap mixA mixB combine
  rw [← b, show K*mixing D K*D = 1 - K*(1-mixing D K)/D by linarith]
  ring

/-- The real LP and its gap survive an arbitrary reduction of dimension above one. -/
theorem Feasible.interpolate (h : Feasible n D A B S) (hk : 1 < K) (hd : K ≤ D) :
    Feasible n K (mixA D K A B) (mixB D K A B) (mixS n D K S) ∧
    ∀ i, gap (mixA D K A B) (mixB D K A B) i = 0 ↔ gap A B i = 0 := by
  obtain ⟨ht,ht1,hr⟩ := mixing_bounds hk hd
  have hs : 0 < D := by linarith
  have hp := mul_nonneg ht hs.le
  have hu : 0 ≤ 1-mixing D K := by nlinarith
  refine ⟨⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [mixA, combine, h.originA, h.originB]
  · simpa [mixB, combine, h.originA, h.originB] using (mix_identities hk hd).1
  · intro i hi
    exact add_nonneg (mul_nonneg hu (h.posA i hi))
      (mul_nonneg ht ((h.posA i hi).trans (h.ge i hi)))
  · intro i hi
    apply sub_nonneg.mp
    change 0 ≤ gap _ _ i
    rw [mix_gap hk hd]
    exact mul_nonneg hr.le (sub_nonneg.mpr (h.ge i hi))
  · intro i hi
    unfold mixS combine twist
    rw [← mul_assoc, ← add_mul]
    apply mul_nonneg _ (h.posS i hi)
    rcases neg_one_pow_eq_or ℝ (n+i) with e | e <;> rw [e] <;> nlinarith
  · intro x y
    unfold mixB mixA
    rw [form_combine, h.dual]
    unfold mac
    rw [form_combine]
    change _ = K*((1-mixing D K)*mac n A x y + mixing D K*mac n B x y)
    rw [h.mac_B]
    unfold mac
    field_simp
    ring
  · intro x y
    unfold mixS mixA
    rw [form_combine, h.spin]
    unfold shadow
    rw [form_combine]
    change _ = (1-mixing D K)*shadow n A x y + mixing D K*shadow n B x y
    rw [h.shadow_B]
    unfold shadow
    ring
  · intro i
    rw [mix_gap hk hd, mul_eq_zero, or_iff_right hr.ne']

/-! ## From Pauli commutation sums to homogeneous forms

The alphabet is I, X, Y, Z in that order. The hypotheses of
`Pauli.toFeasible` are individual Pauli trace inequalities and commutation
sums. In particular, no identity for a weight enumerator is a hypothesis.
-/

namespace Pauli

abbrev Letter := Fin 4
abbrev Word (n : ℕ) := Fin n → Letter

def wt (u : Word n) := (Finset.univ.filter fun i => u i ≠ 0).card
def commSign (i j : Letter) : ℝ := if i = 0 ∨ j = 0 ∨ i = j then 1 else -1
def localWeight (i : Letter) (x y : ℝ) := if i = 0 then x else y

def aggregate (a : Word n → ℝ) : Weights :=
  fun j => ∑ u : Word n with wt u = j, a u

def fourier (a : Word n → ℝ) (u : Word n) : ℝ :=
  ∑ v : Word n, a v * ∏ i : Fin n, (commSign (u i) (v i) / 2)

def flip (a : Word n → ℝ) (v : Word n) : ℝ := (-1 : ℝ)^wt v * a v

theorem wt_le (u : Word n) : wt u ≤ n := by
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => u i ≠ 0))

theorem wt_zero (u : Word n) : wt u = 0 ↔ u = fun _ => 0 := by
  constructor
  · intro e
    funext i
    by_contra hi
    have z : (Finset.univ.filter fun i => u i ≠ 0) = ∅ := Finset.card_eq_zero.mp e
    have m : i ∈ Finset.univ.filter fun i => u i ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
    rw [z] at m
    exact Finset.notMem_empty _ m
  · rintro rfl
    simp [wt]

theorem aggregate_zero (a : Word n → ℝ) : aggregate a 0 = a (fun _ => 0) := by
  unfold aggregate
  apply Finset.sum_eq_single_of_mem
  · simp [wt]
  · intro b hb hne
    exact (hne ((wt_zero b).mp (Finset.mem_filter.mp hb).2)).elim

theorem local_transform (j : Letter) (x y : ℝ) :
    (∑ i : Letter, commSign i j / 2 * localWeight i x y) =
      localWeight j (mx x y) (my x y) := by
  fin_cases j <;> simp +decide [Fin.sum_univ_four, commSign, localWeight, mx, my] <;> ring

theorem weight_product (u : Word n) (x y : ℝ) :
    (∏ i, localWeight (u i) x y) = x^(n-wt u)*y^wt u := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin n))) (fun i => u i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter fun i => u i = 0).card = n-wt u := by
    unfold wt
    exact Nat.eq_sub_of_add_eq h
  unfold localWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, e]
  rfl

theorem aggregate_eval (a : Word n → ℝ) (x y : ℝ) :
    form n (aggregate a) x y = ∑ u : Word n, a u * ∏ i, localWeight (u i) x y := by
  have maps : ∀ u ∈ (Finset.univ : Finset (Word n)), wt u ∈ Finset.range (n+1) :=
    fun u _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le u))
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun u => a u * ∏ i, localWeight (u i) x y)]
  unfold form aggregate
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [weight_product, (Finset.mem_filter.mp hu).2, mul_assoc]

theorem aggregate_fourier (a : Word n → ℝ) (x y : ℝ) :
    form n (aggregate (fourier a)) x y = mac n (aggregate a) x y := by
  unfold mac
  rw [aggregate_eval, aggregate_eval]
  simp only [fourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Letter)
        (fun i j => commSign j (v i) / 2 * localWeight j x y)]
  simp only [local_transform]

theorem aggregate_flip (a : Word n → ℝ) (x y : ℝ) :
    form n (aggregate (flip a)) x y = form n (aggregate a) x (-y) := by
  rw [aggregate_eval, aggregate_eval]
  apply Finset.sum_congr rfl
  intro v _
  rw [weight_product, weight_product, neg_eq_neg_one_mul y, mul_pow]
  unfold flip
  ring

theorem toFeasible {a b s : Word n → ℝ} (hk : 1 < K)
    (a0 : a (fun _ => 0) = 1) (b0 : b (fun _ => 0) = 1)
    (apos : ∀ u, 0 ≤ a u) (variance : ∀ u, a u ≤ b u) (spos : ∀ u, 0 ≤ s u)
    (comm : ∀ u, b u = K * fourier a u)
    (spinComm : ∀ u, s u = fourier (flip a) u) :
    Feasible n K (aggregate a) (aggregate b) (aggregate s) := by
  refine ⟨hk, (aggregate_zero a).trans a0, (aggregate_zero b).trans b0,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => Finset.sum_nonneg fun u _ => apos u
  · exact fun _ _ => Finset.sum_le_sum fun u _ => variance u
  · exact fun _ _ => Finset.sum_nonneg fun u _ => spos u
  · intro x y
    rw [← aggregate_fourier, aggregate_eval, aggregate_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [comm, mul_assoc]
  · intro x y
    rw [funext spinComm, aggregate_fourier]
    unfold mac shadow
    exact aggregate_flip _ _ _

def residual (a b : Word n → ℝ) (u : Word n) := b u - a u

theorem aggregate_residual (a b : Word n → ℝ) :
    aggregate (residual a b) = gap (aggregate a) (aggregate b) := by
  funext i
  simp only [aggregate, residual, gap, Finset.sum_sub_distrib]

/-- Equation (1) for the actual transforms of an array indexed by all Pauli
words. This uses no restriction on the rank except K > 1 and no purity input. -/
theorem signs {a b s : Word n → ℝ} (hk : 1 < K)
    (a0 : a (fun _ => 0) = 1) (b0 : b (fun _ => 0) = 1)
    (apos : ∀ u, 0 ≤ a u) (variance : ∀ u, a u ≤ b u) (spos : ∀ u, 0 ≤ s u)
    (comm : ∀ u, b u = K * fourier a u)
    (spinComm : ∀ u, s u = fourier (flip a) u) :
    let P := aggregate (residual a b)
    let Q := aggregate (fourier (residual a b))
    let Z := aggregate (fourier (flip (residual a b)))
    (∃ i, i ≤ n ∧ P i ≠ 0) ∧
      ∀ i, i ≤ n → 0 ≤ P i ∧ 0 ≤ Q i + P i/K ∧
        (P i = 0 → 0 ≤ Q i) ∧ (-1 : ℝ)^(n+i)*Z i = |Z i| := by
  have h := toFeasible hk a0 b0 apos variance spos comm spinComm
  have hq : ∀ x y, form n (aggregate (fourier (residual a b))) x y =
      mac n (gap (aggregate a) (aggregate b)) x y := by
    intro x y
    rw [aggregate_fourier, aggregate_residual]
  have hz : ∀ x y, form n (aggregate (fourier (flip (residual a b)))) x y =
      shadow n (gap (aggregate a) (aggregate b)) x y := by
    intro x y
    rw [aggregate_fourier]
    unfold mac shadow
    rw [aggregate_flip, aggregate_residual]
  dsimp only
  rw [aggregate_residual]
  exact ⟨h.nonzero, fun _ hi => h.signs hq hz hi⟩

end Pauli

#print axioms Pauli.toFeasible
#print axioms Pauli.signs
#print axioms Feasible.transforms
#print axioms Feasible.signs
#print axioms Feasible.nonzero
#print axioms Feasible.interpolate

end QuantumLP
