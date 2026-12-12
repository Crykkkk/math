import Amplify.UMHullCompact
import Amplify.UMRec

/-! Finite mixtures associated with a subtree. Conservation of the two level sums lets the errors halve at each extra level. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {J : Type}
variable [Fintype J] {M : List (J → Bool) → ℝ} {Z : List (J → Bool) → J → ℝ}
  {u v : List (J → Bool)}
namespace Rec
variable (h : Rec M Z)
include h

theorem moment_in_cube {x : J → ℝ} (hv : x ∈ cube v) (j : J) :
    |levelMass M v * x j - moment M Z v j| ≤ M v := by
  have hl := mul_le_mul_of_nonneg_left (hv j).1 (h.level_nonneg v)
  have hu := mul_le_mul_of_nonneg_left (hv j).2 (h.level_nonneg v)
  rw [mul_add,scales] at hu
  rw [moment,abs_le]
  constructor <;> linarith only [hl,hu,h.bounds v j]

theorem moment_mixture {P : Set (J → ℝ)}
    (meet : ∀ w, 0 < M w → ∃ y ∈ P, y ∈ cube w)
    (n : ℕ) (hv : 0 < M v) :
    ∃ y ∈ convexHull ℝ P, ∀ j,
      |levelMass M v * y j - moment M Z v j| ≤ (1/2:ℝ)^n * M v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨y,hy,hyv⟩ := meet v hv
    refine ⟨y,subset_convexHull ℝ P hy,fun j => ?_⟩
    simpa only [pow_zero,one_mul] using h.moment_in_cube hyv j
  | succ n ih =>
    have ht (b : J → Bool) :
        ∃ y ∈ convexHull ℝ P, ∀ j, |levelMass M (v ++ [b]) * y j -
          moment M Z (v ++ [b]) j| ≤ (1/2:ℝ)^n * M (v ++ [b]) := by
      rcases (h.nn (v ++ [b])).eq_or_lt with e|hp
      · obtain ⟨y,hy,_⟩ := meet v hv
        refine ⟨y,subset_convexHull ℝ P hy,fun j => ?_⟩
        simp [moment,levelMass,h.at_zero e.symm,e.symm]
      · exact ih hp
    choose y hy he using ht
    have hpos : 0 < levelMass M v := mul_pos (by positivity) hv
    let c (b : J → Bool) := (levelMass M v)⁻¹ * levelMass M (v ++ [b])
    have hc : ∀ b, 0 ≤ c b := fun _ =>
      mul_nonneg (inv_nonneg.mpr hpos.le) (h.level_nonneg _)
    have hs : ∑ b, c b = 1 := by
      unfold c
      rw [← mul_sum,← h.level_sum v,inv_mul_cancel₀ hpos.ne']
    refine ⟨∑ b, c b • y b,(convex_convexHull ℝ P).sum_mem
      (fun b _ => hc b) hs (fun b _ => hy b),?_⟩
    intro j
    have hm : levelMass M v * (∑ b, c b • y b) j =
        ∑ b, levelMass M (v ++ [b]) * y b j := by
      rw [Finset.sum_apply,Finset.mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Pi.smul_apply,smul_eq_mul,← mul_assoc]
      unfold c
      rw [mul_inv_cancel_left₀ hpos.ne']
    rw [hm,h.moment_sum v,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (fun b _ => he b j)).trans (le_of_eq ?_)
    rw [← mul_sum,h.mass v,pow_succ]
    ring

end Rec
end Amplify.U.Stream

