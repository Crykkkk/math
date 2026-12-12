import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
Two spectral reductions. All inner products are unnormalized finite sums.
The first turns a Schur-complement inequality for two observations into
the three-column estimate. The second is the local-to-global step of
Caputo's binary collision method, with unordered edges as its index set.
-/
noncomputable section
open Finset
namespace RectangleBath.Spectral
variable {Ω : Type} [Fintype Ω]

def ip (x y : Ω → ℝ) := ∑ s, x s * y s

theorem square (f : Ω → ℝ) : 0 ≤ ip f f := sum_nonneg fun _ _ => mul_self_nonneg _

theorem sum_left {I : Type} (A : Finset I) (v : I → Ω → ℝ) (f : Ω → ℝ) :
    ip (∑ i ∈ A, v i) f = ∑ i ∈ A, ip (v i) f := by
  simp only [ip, Finset.sum_apply, Finset.sum_mul]
  rw [sum_comm]

theorem sum_right {I : Type} (A : Finset I) (v : I → Ω → ℝ) (f : Ω → ℝ) :
    ip f (∑ i ∈ A, v i) = ∑ i ∈ A, ip f (v i) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  rw [sum_comm]

/-- w is the third conditional expectation of u+v. Orthogonality
against z, the third projection of f, suffices. -/
theorem schur_to_triple (f u v z w : Ω → ℝ)
    (pull : ip (u+v) z = ip w z)
    (schur : ip w w ≤ ip (u-v) (u-v)) :
    ip f f ≤ ip (f-u) (f-u) + ip (f-v) (f-v) + ip (f-z) (f-z) := by
  have pol : ip (f-u) (f-u) + ip (f-v) (f-v) + ip (f-z) (f-z) - ip f f =
      (ip (u-v) (u-v) - ip w w + ip (w-z) (w-z)
      + ip (f+f-u-v-z) (f+f-u-v-z)) / 2
      + (ip w z - ip (u+v) z) := by
    rw [← sub_eq_iff_eq_add, eq_div_iff (show (2:ℝ) ≠ 0 by norm_num)]
    unfold ip
    simp only [Pi.add_apply, Pi.sub_apply, ← sum_add_distrib, ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  linarith [square (w-z),square (f+f-u-v-z)]

/-- The total energy of overlapping pairs can be charged to triples
with multiplicity one. Disjoint pairs contribute nonnegative terms. -/
theorem cover {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
    (F : T → Finset I) (b : I → I → ℝ)
    (tri : ∀ t, 0 ≤ ∑ i ∈ F t, ∑ j ∈ F t, b i j)
    (count : ∀ i j, b i j = 0 ∨
      ((univ.filter fun t => i ∈ F t ∧ j ∈ F t).card = 1) ∨
      (0 ≤ b i j ∧ (univ.filter fun t => i ∈ F t ∧ j ∈ F t).card = 0)) :
    0 ≤ ∑ i, ∑ j, b i j := by
  let a := fun t i j => if i ∈ F t ∧ j ∈ F t then b i j else 0
  have hr (t : T) : 0 ≤ ∑ i, ∑ j, a t i j := by
    have he (i : I) : (∑ j, a t i j) = if i ∈ F t then ∑ j ∈ F t, b i j else 0 := by
      by_cases h : i ∈ F t
      · simp [a,h]
      · simp [a,h]
    simp_rw [he]
    simpa [← Finset.sum_filter] using tri t
  have h (i j : I) : (∑ t, a t i j) ≤ b i j := by
    unfold a
    rw [← Finset.sum_filter, Finset.sum_const]
    rcases count i j with h|h|⟨h,k⟩
    · simp [h]
    · simp [h]
    · simpa [k] using h
  have hm := Finset.sum_nonneg (s := univ) fun t _ => hr t
  rw [Finset.sum_comm] at hm
  exact hm.trans (Finset.sum_le_sum fun i _ => by
    rw [sum_comm]
    exact Finset.sum_le_sum fun j _ => h i j)

theorem caputo_square {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
    (F : T → Finset I) (v : I → Ω → ℝ) (f : Ω → ℝ)
    (proj : ∀ i, ip (v i) (v i) = ip f (v i))
    (localSq : ∀ t, ip f (∑ i ∈ F t, v i) ≤ ip (∑ i ∈ F t, v i) (∑ i ∈ F t, v i))
    (pairs : ∀ i j, i ≠ j →
      ((univ.filter fun t => i ∈ F t ∧ j ∈ F t).card = 1) ∨
      (0 ≤ ip (v i) (v j) ∧ (univ.filter fun t => i ∈ F t ∧ j ∈ F t).card = 0)) :
    ip f (∑ i, v i) ≤ ip (∑ i, v i) (∑ i, v i) := by
  let b := fun i j => ip (v i) (v j) - (if j=i then ip f (v i) else 0)
  have formula (A : Finset I) :
      ∑ i ∈ A, ∑ j ∈ A, b i j = ip (∑ i ∈ A, v i) (∑ i ∈ A, v i) - ip f (∑ i ∈ A, v i) := by
    rw [sum_left,sum_right,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    simp [b, sum_sub_distrib, hi, sum_right]
  have ht (t : T) : 0 ≤ ∑ i ∈ F t, ∑ j ∈ F t, b i j := by
    rw [formula]
    exact sub_nonneg.mpr (localSq t)
  have hc := cover F b ht (fun i j => by
    by_cases h : j = i
    · left; subst j; simp [b,proj]
    · right; simpa only [b, if_neg h, sub_zero] using pairs i j (Ne.symm h))
  rw [formula] at hc
  exact sub_nonneg.mp hc

theorem eigenvalue {lam : ℝ} (f g : Ω → ℝ) (hn : 0 < ip f f) (hp : 0 < lam)
    (he : g = fun x => lam * f x) (hs : ip f g ≤ ip g g) :
    1 ≤ lam := by
  have hl : ip f g = lam * ip f f := by
    rw [he, ip, ip, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hr : ip g g = lam * (lam * ip f f) := by
    rw [he, ip, ip, Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hl,hr] at hs
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hs) (mul_pos hp hn)
end RectangleBath.Spectral
