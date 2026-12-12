import Amplify.UTBody
import Amplify.UMMixtures

/-! The upper inclusion for a compact section. Positive nodes extend arbitrarily far through the allowed prefixes, even when the exclusion list includes dead ends. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {J : Type}
variable [Fintype J] {M : List (J → Bool) → ℝ} {Z : List (J → Bool) → J → ℝ}
  {u v : List (J → Bool)}
namespace Rec
variable (h : Rec M Z)
include h

open Filter Topology
variable {D : List (J → Bool) → Prop}

theorem positive_good (kill : ∀ w, D w → M w = 0) (hv : 0 < M v) : Good D v := by
  intro u hu hd
  exact (h.prefix_pos hv hu).ne' (kill u hd)

theorem positive_live (kill : ∀ w, D w → M w = 0) (hv : 0 < M v) (n : ℕ) :
    ∃ w, v <+: w ∧ n ≤ w.length ∧ Good D w := by
  obtain ⟨w,p,l,hw⟩ := h.extend_pos hv n
  exact ⟨w,p,l,h.positive_good kill hw⟩

theorem positive_meets (kill : ∀ w, D w → M w = 0) (w : List (J → Bool))
    (hw : 0 < M w) : ∃ y ∈ Body D, y ∈ cube w := by
  obtain ⟨y,hc,hy⟩ := Set.not_disjoint_iff.mp (live_meets (h.positive_live kill hw))
  exact ⟨y,hy,hc⟩

theorem upper_compact {P : Set (J → ℝ)} (hp : IsCompact P)
    (meet : ∀ w, 0 < M w → ∃ y ∈ P, y ∈ cube w) (hm : 0 < M []) :
    ∃ y ∈ convexHull ℝ P, M [] • y = Z [] := by
  choose y hy he using (fun n => h.moment_mixture meet n hm)
  have lim : Tendsto (fun n => M [] • y n) atTop (𝓝 (Z [])) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n * M []) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_const (M [])
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
    simpa [Real.norm_eq_abs,moment,levelMass] using he n j
  have hc := (compact_convexHull hp).image
    (show Continuous (fun z : J → ℝ => M [] • z) from continuous_const.smul continuous_id)
  exact hc.isClosed.mem_of_tendsto lim (Eventually.of_forall fun n => ⟨y n,hy n,rfl⟩)

theorem upper_scaled (kill : ∀ w, D w → M w = 0) (hm : 0 < M []) :
    ∃ y ∈ convexHull ℝ (Body D), M [] • y = Z [] :=
  h.upper_compact (Body.compact D) (h.positive_meets kill) hm

theorem upper (kill : ∀ w, D w → M w = 0) (hn : M [] = 1) :
    Z [] ∈ convexHull ℝ (Body D) := by
  obtain ⟨y,hy,he⟩ := h.upper_scaled kill (by rw [hn]; exact zero_lt_one)
  rw [hn,one_smul] at he
  exact he ▸ hy

end Rec
end Amplify.U.Stream

