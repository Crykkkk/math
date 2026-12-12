import Amplify.UMPBound

/-! Compactness for varying finite approximants. A uniform frame bound and vanishing defects give a point in the same closed source cone. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}
open Filter Topology
variable [Fintype Q] [Fintype A] [Fintype I] {J : Type}
set_option synthInstance.maxSize 2048

def SectionLift (T : Table Q A I) (S : Set (Profile (Key T))) (read : J → Q) (x : J → ℝ) (C : ℝ) :=
  ∃ h ∈ S, eval (defect T) h = 0 ∧ eval (frameRow T) h ≤ C ∧
    ∀ j, eval (readRow T (read j)) h = x j

theorem lift_of_tendsto {S : Set (Profile (Key T))} (hs : IsClosed S)
    (ha : S ⊆ admissible (Key T)) (read : J → Q) (x : J → ℝ) (C : ℝ)
    (g : ℕ → Profile (Key T)) (hg : ∀ n, g n ∈ S)
    (hd : Tendsto (fun n => eval (defect T) (g n)) atTop (𝓝 0))
    (hf : ∀ n, eval (frameRow T) (g n) ≤ C)
    (hc : ∀ j, Tendsto (fun n => eval (readRow T (read j)) (g n)) atTop (𝓝 (x j))) :
    SectionLift T S read x C := by
  let B := Set.Icc (0 : Profile (Key T)) (fun s => C + (s.card:ℝ))
  have hb : ∀ᶠ n in atTop, g n ∈ B := by
    filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have h := profile_bound (ha (hg n))
    refine ⟨fun s => (h s).1, fun s => (h s).2.trans ?_⟩
    exact add_le_add (hf n) (mul_le_of_le_one_right (by positivity) hn.le)
  obtain ⟨a,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have ht (f : Form (Key T)) : Tendsto (fun k => eval f (g (φ k))) atTop (𝓝 (eval f a)) :=
    ((continuous_eval f).tendsto a).comp hlim
  exact ⟨a,hs.mem_of_tendsto hlim (Eventually.of_forall (fun k => hg (φ k))),
    tendsto_nhds_unique (ht _) (hd.comp hφ.tendsto_atTop),
    le_of_tendsto (ht _) (Eventually.of_forall (fun k => hf (φ k))),
    fun j => tendsto_nhds_unique (ht _) ((hc j).comp hφ.tendsto_atTop)⟩

end Amplify.U

