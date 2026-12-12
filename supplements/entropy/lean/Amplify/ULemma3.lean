import Amplify.UApprox
import Amplify.UDomains
import Amplify.URoutes
import Amplify.UCWord
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Evaluation of a recursively enumerable word language. All coordinates
use the same integer forms over arbitrary finite laws and all fields.
No closure is needed on the target side when the defect is zero. -/
noncomputable section
namespace Amplify.U
open Classical Finset Tree
set_option synthInstance.maxSize 2048
variable {B J K : Type} [Fintype J] [Fintype K]

def imageAt {I : Type} (rows : I → Form K) (g : Profile K) := fun i => eval (rows i) g

theorem Tree.Near.dist {bit : B → J → Bool} {D : List B → Prop} {A : ℕ}
    {δ : ℝ} {x : Option J → ℝ} (near : Near bit D A δ x) (nn : 0 ≤ δ) :
    Metric.infDist x (closedCone (generators bit D)) ≤ (factor A:ℝ)*δ := by
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨y,hy,b⟩ := near ε ep
  have hc : y ∈ closedCone (generators bit D) := subset_closure hy
  refine le_trans (Metric.infDist_le_dist_of_mem hc) ((dist_pi_le_iff (by positivity)).mpr ?_)
  intro j
  rw [Real.dist_eq]
  exact b j

def Lift {I : Type} (S : Set (Profile K)) (cost : Form K) (rows : I → Form K)
    (x : I → ℝ) : Prop :=
  ∃ g ∈ S, eval cost g = 0 ∧ ∃ a : ℝ, 0 < a ∧ imageAt rows g = a • x

structure Evaluates (bit : B → J → Bool) (D : List B → Prop) (A : ℕ)
    (cost : Form K) (rows : Option J → Form K) : Prop where
  upper : ∀ g ∈ admissible K,
    0 ≤ eval cost g ∧ Near bit D A (eval cost g) (imageAt rows g) ∧
    (eval cost g = 0 → Hull (generators bit D) (imageAt rows g))
  binary : ∀ w, D w → Lift (binaryRaw K) cost rows (ray bit w)
  ranks : ∀ w, D w → ∀ (k : Type) [Field k], Lift (rankRaw K k) cost rows (ray bit w)

theorem Evaluates.distance {bit : B → J → Bool} {D : List B → Prop} {A : ℕ}
    {cost : Form K} {rows : Option J → Form K} (h : Evaluates bit D A cost rows)
    (g : Profile K) (hg : g ∈ admissible K) :
    0 ≤ eval cost g ∧
    Metric.infDist (imageAt rows g) (closedCone (generators bit D)) ≤
      (factor A:ℝ)*eval cost g := by
  obtain ⟨nn,b,_⟩ := h.upper g hg
  exact ⟨nn,b.dist nn⟩

variable [Fintype B] [Nonempty B]

namespace Device
variable {Q A : Type} [Fintype Q] [Fintype A] (d : Device Q A B J)

theorem evaluates (fresh : Fixed.Fresh d.M) :
    Evaluates d.bit d.accepts d.budget (defect d.table) d.rows where
  upper _ m := evaluation (sound_of_admissible m)
  binary w hw := by
    obtain ⟨R,hR⟩ := has_routes fresh hw
    have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨_,R.mem_binary,R.binary_model.1,3 * 2^w.length * Real.log 2,by positivity,?_⟩
    funext j
    rw [imageAt,rows,R.binary_model.2.1,hR,Pi.smul_apply,smul_eq_mul]
    ring
  ranks w hw k _ := by
    obtain ⟨R,hR⟩ := has_routes fresh hw
    refine ⟨_,R.mem_rank k,(R.rank_model k).1,3 * 2^w.length,by positivity,?_⟩
    funext j
    rw [imageAt,rows,(R.rank_model k).2.1,hR,Pi.smul_apply,smul_eq_mul]
    ring
end Device

/-- Lemma 3, from the mathematical definition of a c.e. word language.
The effective constant in the distance bound is 4096(6A+10). -/
theorem lemma3 [Primcodable B] (bit : B → J → Bool) (D : List B → Prop) (re : REPred D) :
    ∃ (K : Type) (_ : Fintype K) (A : ℕ) (cost : Form K) (rows : Option J → Form K),
      Evaluates bit D A cost rows ∧ 0 < factor A ∧
      ∀ g ∈ admissible K, 0 ≤ eval cost g ∧
        Metric.infDist (imageAt rows g) (closedCone (generators bit D)) ≤
          (factor A:ℝ)*eval cost g := by
  obtain ⟨Q,A,fq,fa,M,enc,fresh,ok⟩ := word_machine D re
  let d : Device Q A B J := ⟨M,enc,bit,enc (Classical.arbitrary B)⟩
  have e : D = d.accepts := funext fun w => propext (ok w)
  have he : Evaluates bit D d.budget (defect d.table) d.rows := by
    rw [e]
    exact d.evaluates fresh
  exact ⟨Key d.table,inferInstance,d.budget,_,_,he,by unfold factor; omega,he.distance⟩

end Amplify.U
