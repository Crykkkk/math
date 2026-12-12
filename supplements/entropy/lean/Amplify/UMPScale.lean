import Amplify.UMPFinite
import Amplify.UMPLift

/-! Normalize by the three columns and the field entropy unit. The same readouts and frame bounds hold for all source cones. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}
open Filter Topology
variable [Fintype Q] [Fintype A] [Fintype I] {J : Type}
set_option synthInstance.maxSize 2048

namespace PartialRoutes

def Normalized (R : PartialRoutes T) (s : ℕ) (h : Profile (Key T)) :=
  eval (defect T) h ≤ ((tests T).card : ℝ) / 3 * ((R.lost:ℝ) / s) ∧
  (∀ q, eval (readRow T q) h = (R.count q:ℝ) / s) ∧
  eval (frameRow T) h = 2 * ((Fintype.card R.Index:ℝ) / s)

theorem normalize (R : PartialRoutes T) {s : ℕ} (hs : 0 < s)
    {S : Set (Profile (Key T))} {h : Profile (Key T)} (m : h ∈ S)
    {a : ℝ} (ha : 0 < a)
    (hd : eval (defect T) h ≤ ((tests T).card:ℝ) * R.lost * a)
    (hr : ∀ q, eval (readRow T q) h = 3 * ↑(R.count q) * a)
    (hf : eval (frameRow T) h = 6 * ↑(Fintype.card R.Index) * a) :
    ∃ g ∈ closedCone S, R.Normalized s g := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  let c := (3 * (s:ℝ) * a)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c • h,closedCone.scale hc (closedCone.basic m),?_,fun q => ?_,?_⟩
  · rw [eval_on_smul]
    refine (mul_le_mul_of_nonneg_left hd hc).trans (le_of_eq ?_)
    unfold c
    field_simp
  · rw [eval_on_smul,hr]
    unfold c
    field_simp
  · rw [eval_on_smul,hf]
    unfold c
    field_simp
    ring

theorem normalize_rank (R : PartialRoutes T) {s : ℕ} (hs : 0 < s) (k : Type) [Field k] :
    ∃ g ∈ rankCone (Key T) k, R.Normalized s g := by
  obtain ⟨hd,hr,hf⟩ := R.rank_model k
  apply R.normalize hs (R.mem_rank k) (a:=1) zero_lt_one
  · simpa only [mul_one] using hd
  · simpa only [mul_one] using hr
  · simpa only [mul_one] using hf

theorem normalize_entropy (R : PartialRoutes T) {s : ℕ} (hs : 0 < s) :
    ∃ g ∈ entropyCone (Key T), R.Normalized s g := by
  obtain ⟨hd,hr,hf⟩ := R.binary_model
  exact R.normalize hs (binary_entropy R.mem_binary) (Real.log_pos (by norm_num)) hd hr hf

end PartialRoutes
end Amplify.U

