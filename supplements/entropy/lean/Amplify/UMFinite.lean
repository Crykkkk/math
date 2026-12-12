import Amplify.UForms
import Amplify.UMRead

/-! Lemma 2, finite models. The same integer rows give the exact readouts over every field and over uniform binary linear sources. -/
noncomputable section
namespace Amplify.U.Routes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
variable (R : Routes τ)

set_option synthInstance.maxSize 2048

abbrev Binary := R.Space (ZMod 2)
def binary : Values τ (Obs R.Binary) := BinaryRow.obs ∘ R.values (ZMod 2)

theorem binary_stable (k : Key τ) : Model.Stable (R.binary k) :=
  BinaryRow.obs_stable _

theorem binary_linear (k : Key τ) :
    R.binary k = Obs.read (R.linear (ZMod 2) k) := by
  apply Obs.ext
  intro x y
  exact (BinaryRow.rel_obs _ x y).trans (R.rel_model _ _ _)

variable [Fintype Q] [Fintype A] [Fintype I]

theorem binary_scale (f : Form (Key τ)) :
    eval f (profile (Law.uniform R.Binary).H R.binary) =
      eval f (profile Rank.H (R.values (ZMod 2))) * Real.log 2 := by
  rw [eval,eval,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc]
  exact congrArg (fun x : ℝ => (f s : ℝ) * x) (BinaryRow.binary s (R.values (ZMod 2)))

theorem rank_model (K : Type) [Field K] :
    eval (defect τ) (profile Rank.H (R.values K)) = 0 ∧
    (∀ q, eval (readRow τ q) (profile Rank.H (R.values K)) = 3 * ↑(R.count q)) ∧
    eval (frameRow τ) (profile Rank.H (R.values K)) = 6 * ↑(Fintype.card R.Index) := by
  refine ⟨compile_zero _ Rank.shannon R.laws,fun q => ?_,?_⟩
  · rw [eval_read,R.read_count]
  · rw [eval_frame,R.frame_sum]

theorem binary_model :
    eval (defect τ) (profile (Law.uniform R.Binary).H R.binary) = 0 ∧
    (∀ q, eval (readRow τ q) (profile (Law.uniform R.Binary).H R.binary) =
      3 * ↑(R.count q) * Real.log 2) ∧
    eval (frameRow τ) (profile (Law.uniform R.Binary).H R.binary) =
      6 * ↑(Fintype.card R.Index) * Real.log 2 := by
  obtain ⟨a,b,c⟩ := R.rank_model (ZMod 2)
  simp [binary_scale,a,b,c]

theorem binary_laws : Laws (bound (Law.uniform R.Binary).H 0) R.binary := by
  have h := (compile_upper R.binary (Law.uniform _).shannon).2
  rw [R.binary_model.1] at h
  exact h

end Amplify.U.Routes

