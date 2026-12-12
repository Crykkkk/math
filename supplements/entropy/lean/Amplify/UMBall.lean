import Amplify.UMOut

/-! Relative-ball absorption. Only the projection perturbation is charged. The score perturbation is absorbed in the center coefficient. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type}
variable {D : List (Letter J) → Prop} {i : ℕ} {P : J → J → ℚ} {a : J → ℚ} {L G : ℕ}

variable [Fintype J]

def size (P : J → J → ℚ) : ℝ := ∑ j, ∑ k, |(P j k:ℝ)|

theorem size_nn (P : J → J → ℚ) : 0 ≤ size P := by
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))

theorem proj_bound {y : J → ℝ} {e : ℝ} (hn : 0 ≤ e) (hy : ∀ k, |y k| ≤ e) (j : J) :
    |proj P y j| ≤ size P * e := by
  rw [proj_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := (∑ k, |(P j k:ℝ)|) * e)
  · rw [sum_mul]
    exact sum_le_sum fun k _ => by rw [abs_mul]; gcongr; exact hy _
  · exact mul_le_mul_of_nonneg_right
      (single_le_sum (f:=fun i => ∑ k, |(P i k:ℝ)|)
        (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ j)) hn

def Ball (D : List (Letter J) → Prop) (i : ℕ) (P : J → J → ℚ) (a : J → ℚ) (r : ℝ) : Prop :=
  ∀ z ∈ LinearMap.range (proj P), (∀ j, |z j| ≤ r) →
    Hull (target D i) ((fun j => (a j:ℝ)) + z)

variable {r : ℝ}

theorem absorb (ball : Ball D i P a r) {u : ℝ} (hu : 0 < u) (y : J → ℝ)
    (hy : ∀ j, |proj P y j| ≤ r*u) :
    Hull (target D i) (proj P y + u • (fun j => (a j:ℝ))) := by
  have hz : ∀ j, |(u⁻¹ • proj P y) j| ≤ r := by
    intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu,mul_comm]
    exact hy j
  have h := Hull.scale u hu.le (ball (u⁻¹ • proj P y)
      ((LinearMap.range (proj P)).smul_mem _ (LinearMap.mem_range_self _ _)) hz)
  rw [smul_add,smul_inv_smul₀ hu.ne',add_comm] at h
  exact h

theorem choose_left (i : ℕ) (P : J → J → ℚ) (hr : 0 < r) :
    ∃ L : ℕ, 0 < (L:ℝ) ∧ size P ≤ r * ((L:ℝ) * ((mark i:ℝ)^2/4)) := by
  let t := (mark i:ℝ)^2/4
  have ht : 0 < t := by unfold t; exact div_pos (sq_pos_of_pos (mark_pos _)) (by norm_num)
  obtain ⟨L,hL⟩ := exists_nat_gt (size P / (r*t))
  refine ⟨L,lt_of_le_of_lt (div_nonneg (size_nn _) (by positivity)) hL,?_⟩
  exact le_trans ((div_lt_iff₀ (by positivity : 0 < r*t)).mp hL).le (by unfold t; exact le_of_eq (by ring))

theorem choose_right (A L : ℕ) (P : J → J → ℚ) (hr : 0 < r) :
    ∃ G : ℕ, 3 * size P * ((Tree.factor A:ℝ) + 1) <
      r * ((G:ℝ) - 4 * L * ((Tree.factor A:ℝ) + 1)) := by
  let K := (Tree.factor A:ℝ) + 1
  obtain ⟨G,hG⟩ := exists_nat_gt ((3 * size P * K)/r + 4 * L * K)
  exact ⟨G,(div_lt_iff₀' hr).mp (lt_sub_iff_add_lt.mpr hG)⟩

end Amplify.U.Select

