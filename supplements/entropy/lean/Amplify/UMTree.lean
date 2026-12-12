import Amplify.UMEstimate

/-! Tree approximation implies the closed-cone estimate, uniformly in the word language. -/
noncomputable section
namespace Amplify.U.Tree
open Classical Finset
variable {B J : Type} (bit : B → J → Bool) {D : List B → Prop}
variable [Fintype B] [Nonempty B] {A : ℕ} {δ F : ℝ} {x : Option J → ℝ} {m t : ℕ}

open Filter Topology

theorem geom_zero (c : ℝ) :
    Tendsto (fun n : ℕ => (1/2:ℝ)^n*c) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).mul_const c

theorem near (dnn : 0 ≤ δ) (fnn : 0 ≤ F)
    (h : ∀ m t, Nonempty (Approx bit D A δ F x m t)) : Near bit D A δ x := by
  intro ε hε
  obtain ⟨n, hn⟩ := ((geom_zero (3*F)).eventually (gt_mem_nhds hε)).exists
  obtain ⟨p⟩ := h n n
  refine ⟨prefixSum bit D p.input [] n, ?_, ?_⟩
  · rw [← below_nil]
    exact prefix_hull _ _ _ _ (fun v hv => (p.inp v (by simpa using hv)).1)
  · intro i
    have he := prefix_bound bit p dnn fnn [] n (by simp) i
    rw [p.root,List.length_nil,treeCost_root] at he
    exact he.trans (by gcongr)

end Amplify.U.Tree

