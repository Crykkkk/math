import Mathlib.Analysis.Normed.Module.FiniteDimension
import Amplify.UMTree

/-! A single limiting family of input masses. The horizon-specific witnesses need no consistency assumption. -/
noncomputable section
namespace Amplify.U.Tree
open Classical Finset
variable {B J : Type} (bit : B → J → Bool) {D : List B → Prop}
variable [Fintype B] [Nonempty B] {A : ℕ} {δ F : ℝ} {x : Option J → ℝ} {m t : ℕ}

open Filter Topology

omit [Nonempty B] in
theorem prefix_congr {a b : List B → ℝ} (w : List B) (n : ℕ)
    (h : ∀ v : List B, v.length < w.length + n → a v = b v) :
    prefixSum bit D a w n = prefixSum bit D b w n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have e : ∀ i : B, prefixSum bit D a (w ++ [i]) n = prefixSum bit D b (w ++ [i]) n := by
      intro i
      apply ih
      intro v hv
      simp only [List.length_append,List.length_cons,List.length_nil] at hv
      exact h v (by omega)
    simp only [prefixSum, e, localMass,h w (by omega)]

variable [Fintype J]

omit [Nonempty B] in
theorem prefix_continuous (D : List B → Prop) (w : List B) (n : ℕ) :
    Continuous (fun a => prefixSum bit D a w n) := by
  induction n generalizing w with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [prefixSum]
    apply Continuous.const_smul
    apply Continuous.add
    · simp only [localMass]
      by_cases e : D w
      · simp only [if_pos e]
        exact (continuous_apply w).smul continuous_const
      · simp only [if_neg e]
        exact continuous_const
    · apply continuous_finset_sum
      exact fun b _ => (child bit b).continuous_of_finiteDimensional.comp (ih _)

theorem prefix_limit (fnn : 0 ≤ F) (h : ∀ m t, Nonempty (Approx bit D A 0 F x m t)) :
    ∃ a : List B → ℝ, (∀ w, 0 ≤ a w) ∧
      Tendsto (fun n => prefixSum bit D a [] n) atTop (𝓝 x) := by
  let p (m : ℕ) := (h m m).some
  let u (m : ℕ) (w : List B) := if w.length < m then (p m).input w else 0
  have hbox : ∀ m, u m ∈ Set.Icc (0 : List B → ℝ) (fun _ => F) := by
    intro m
    constructor
    · intro w
      by_cases hw : w.length < m
      · simpa only [Pi.zero_apply, u, if_pos hw] using ((p m).inp w hw).1
      · simp [u,hw]
    · intro w
      by_cases hw : w.length < m
      · simpa only [u,if_pos hw] using ((p m).inp w hw).2
      · simpa only [u,if_neg hw] using fnn
  obtain ⟨a,ha,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨a,ha.1,tendsto_pi_nhds.mpr ?_⟩
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (geom_zero F)
  rw [Real.norm_eq_abs, abs_sub_comm]
  have hl : Tendsto (fun k => |x i - prefixSum bit D (u (φ k)) [] n i|) atTop
      (𝓝 |x i - prefixSum bit D a [] n i|) := by
    exact (tendsto_const_nhds.sub
      (((continuous_apply i).comp (prefix_continuous bit D [] n)).tendsto a |>.comp hlim)).abs
  have hr : Tendsto (fun k => (1/2:ℝ)^n*F + (1/2:ℝ)^(φ k)*(2*F)) atTop (𝓝 ((1/2:ℝ)^n*F)) := by
    simpa using (((geom_zero (2*F)).comp hφ.tendsto_atTop).const_add ((1/2:ℝ)^n*F))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
  have hc : prefixSum bit D (u (φ k)) [] n = prefixSum bit D (p (φ k)).input [] n := by
    apply prefix_congr
    intro v hv
    simp only [List.length_nil,zero_add] at hv
    exact if_pos (lt_of_lt_of_le hv hk)
  rw [hc]
  have he := prefix_bound bit (p (φ k)) le_rfl fnn [] n (by simpa using hk) i
  rw [(p (φ k)).root,treeCost] at he
  exact he.trans (le_of_eq (by ring))

end Amplify.U.Tree

