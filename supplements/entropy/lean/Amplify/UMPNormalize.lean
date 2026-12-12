import Amplify.UMPScale

/-! A sequence of bounded partial routings provides simultaneous zero-defect lifts on all the requested coordinates, including in each fixed-field rank cone. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}
open Filter Topology
variable [Fintype Q] [Fintype A] [Fintype I] {J : Type}
set_option synthInstance.maxSize 2048

namespace PartialRoutes

variable (R : ℕ → PartialRoutes T) (scale : ℕ → ℕ) (read : J → Q) (x : J → ℝ) (C : ℝ)

theorem limit_of_normalized
    (hs : ∀ n, 0 < scale n)
    (hc : ∀ j, Tendsto (fun n => ((R n).count (read j):ℝ) / scale n) atTop (𝓝 (x j)))
    (hf : ∀ n, (Fintype.card (R n).Index:ℝ) ≤ C * scale n)
    (hl : Tendsto (fun n => ((R n).lost:ℝ) / scale n) atTop (𝓝 0))
    {S : Set (Profile (Key T))} (closed : IsClosed S) (ha : S ⊆ admissible (Key T))
    (hw : ∀ n, ∃ g ∈ S, (R n).Normalized (scale n) g) :
    SectionLift T S read x (2*C) := by
  choose g hm h using hw
  refine lift_of_tendsto closed ha read x _ g hm ?_ ?_ ?_
  · have hz : Tendsto (fun n => ((tests T).card:ℝ)/3 * (((R n).lost:ℝ) / scale n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hl.const_mul (((tests T).card:ℝ)/3)
    exact squeeze_zero (fun n => (sound_of_admissible (ha (hm n))).1) (fun n => (h n).1) hz
  · intro n
    rw [(h n).2.2]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (show (0:ℝ) < scale n by exact_mod_cast hs n)).mpr (hf n)) (by norm_num)
  · intro j
    simpa only [(show ∀ n, eval (readRow T (read j)) (g n) =
      ((R n).count (read j):ℝ) / scale n from fun n => (h n).2.1 (read j))] using hc j

theorem limit
    (hs : ∀ n, 0 < scale n)
    (hc : ∀ j, Tendsto (fun n => ((R n).count (read j):ℝ) / scale n) atTop (𝓝 (x j)))
    (hf : ∀ n, (Fintype.card (R n).Index:ℝ) ≤ C * scale n)
    (hl : Tendsto (fun n => ((R n).lost:ℝ) / scale n) atTop (𝓝 0)) :
    SectionLift T (entropyCone (Key T)) read x (2*C) ∧
      ∀ (k : Type) [Field k], SectionLift T (rankCone (Key T) k) read x (2*C) := by
  refine ⟨limit_of_normalized R scale read x C hs hc hf hl isClosed_closure
    (fun _ m => Or.inl m) (fun n => (R n).normalize_entropy (hs n)),?_⟩
  intro k hk
  exact limit_of_normalized R scale read x C hs hc hf hl isClosed_closure
    (fun _ m => Or.inr ⟨k,hk,m⟩) (fun n => (R n).normalize_rank (hs n) k)

end PartialRoutes
end Amplify.U

