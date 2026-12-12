import Amplify.UMSeries
import Amplify.UMLimit

/-! Zero-error finite decoding in any finite number of output coordinates. -/
noncomputable section
namespace Amplify.U.Tree
open Classical Finset
variable {B J : Type} (bit : B → J → Bool) {D : List B → Prop}
variable [Fintype B] [Nonempty B] {A : ℕ} {δ F : ℝ} {x : Option J → ℝ} {m t : ℕ}

variable [Fintype J]

/-- The exact root lies in the finite cone, even if the accepted language is
infinite and different horizons were witnessed by unrelated trees. -/
theorem exact_of_zero (fnn : 0 ≤ F)
    (h : ∀ m t, Nonempty (Approx bit D A 0 F x m t)) :
    Hull (generators bit D) x := by
  obtain ⟨a,ha,hlim⟩ := prefix_limit bit fnn h
  rw [← below_nil]
  exact Hull.of_increments _ rfl (prefix_diff_hull bit a [] · ha) hlim

end Amplify.U.Tree

