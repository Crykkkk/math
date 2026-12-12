import Amplify.UDomains
import Amplify.UMPLaws
import Amplify.UMPSize
import Amplify.UMPRead

/-! Partial finite models. All frame dimensions and root counts are exact. The loss depends on the number of unmatched source slots, with no stack-length factor. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]

variable (R : PartialRoutes τ)
set_option synthInstance.maxSize 2048

abbrev Binary := R.Space (ZMod 2)
def binary : Values τ (Obs R.Binary) := BinaryRow.obs ∘ R.values (ZMod 2)

theorem binary_linear (k : Key τ) :
    R.binary k = Obs.read (R.linear (ZMod 2) k) := by
  apply Obs.ext
  intro x y
  exact (BinaryRow.rel_obs _ x y).trans (R.rel_model _ _ _)

theorem mem_binary : profile (Law.uniform R.Binary).H R.binary ∈ binaryRaw (Key τ) := by
  refine ⟨R.Binary,R.Vec (ZMod 2),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,R.linear (ZMod 2),?_⟩
  exact congrArg (profile (Law.uniform R.Binary).H) (funext R.binary_linear)

theorem mem_rank (k : Type) [Field k] : profile Rank.H (R.values k) ∈ rankRaw (Key τ) k :=
  ⟨Module.Dual k (R.Space k),inferInstance,inferInstance,inferInstance,_,rfl⟩

variable [Fintype Q] [Fintype A] [Fintype I]

theorem binary_scale (f : Form (Key τ)) :
    eval f (profile (Law.uniform R.Binary).H R.binary) =
      eval f (profile Rank.H (R.values (ZMod 2))) * Real.log 2 := by
  rw [eval,eval,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc]
  exact congrArg (fun x : ℝ => (f s : ℝ) * x) (BinaryRow.binary s (R.values (ZMod 2)))

theorem rank_defect (K : Type) [Field K] :
    eval (defect τ) (profile Rank.H (R.values K)) ≤ ((tests τ).card : ℝ) * R.lost := by
  rw [eval_defect]
  have h := (needs_iff Rank.H (R.values K) R.lost).mpr R.laws
  exact (sum_le_sum (s:=tests τ) (fun t ht => h t (mem_filter.mp ht).2)).trans
    (by rw [sum_const,nsmul_eq_mul])

theorem rank_model (K : Type) [Field K] :
    eval (defect τ) (profile Rank.H (R.values K)) ≤ ((tests τ).card : ℝ) * R.lost ∧
    (∀ q, eval (readRow τ q) (profile Rank.H (R.values K)) = 3 * ↑(R.count q)) ∧
    eval (frameRow τ) (profile Rank.H (R.values K)) = 6 * ↑(Fintype.card R.Index) := by
  refine ⟨R.rank_defect K,fun q => ?_,?_⟩
  · rw [eval_read,R.read_count]
  · rw [eval_frame,R.frame_sum]

theorem binary_model :
    eval (defect τ) (profile (Law.uniform R.Binary).H R.binary) ≤
      ((tests τ).card : ℝ) * R.lost * Real.log 2 ∧
    (∀ q, eval (readRow τ q) (profile (Law.uniform R.Binary).H R.binary) =
      3 * ↑(R.count q) * Real.log 2) ∧
    eval (frameRow τ) (profile (Law.uniform R.Binary).H R.binary) =
      6 * ↑(Fintype.card R.Index) * Real.log 2 := by
  obtain ⟨a,b,c⟩ := R.rank_model (ZMod 2)
  refine ⟨?_,fun q => ?_,?_⟩
  · rw [binary_scale]
    exact mul_le_mul_of_nonneg_right a (Real.log_nonneg (by norm_num))
  · rw [binary_scale,b]
  · rw [binary_scale,c]

end Amplify.U.PartialRoutes
