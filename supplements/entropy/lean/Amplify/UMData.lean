import Amplify.UTree

/-! A rational matrix, a rational center, and a relative ball in the finite hull. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type}

variable [Fintype J]

def proj (P : J → J → ℚ) : (J → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x j := ∑ k, (P j k:ℝ) * x k
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem proj_apply (P : J → J → ℚ) (x : J → ℝ) (j : J) :
    proj P x j = ∑ k, (P j k:ℝ) * x k := rfl

structure Geometry (S : Set (J → ℝ)) (P : J → J → ℚ) (a : J → ℚ) : Prop where
  fixed : ∀ y ∈ S, proj P y = y
  ball : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ LinearMap.range (proj P), (∀ j, |z j| ≤ r) →
    Hull S ((fun j => (a j:ℝ)) + z)

end Amplify.U.Select

