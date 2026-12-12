import Amplify.IndexChain

/-!
A quantitative converse for the two-unicast butterfly around an index
graph. The conclusion is an explicit objective value for a conditional
entropy vector. The only hypotheses are the Shannon axioms, source
independence, signal capacities and local network functional dependences.
-/

noncomputable section
namespace Amplify.Capacity
open Finset
variable {L I : Type} [SemilatticeSup L] [OrderBot L]
variable {h : L → ℝ} {x y z u v : L}

/-- Replace observations by an entropy-sufficient tuple. -/
theorem given_fd (sh : Shannon h) (e : condH h x y = 0) (z : L) :
    condH h z y ≤ condH h z x := by
  linarith [sh.triangle z x y]

theorem get_fd (sh : Shannon h) (e : condH h x (y ⊔ z) = 0) :
    condH h x z ≤ condH h y z := by
  linarith [sh.via x y z]

omit [OrderBot L] in
theorem condH_swap (h : L → ℝ) (x y z : L) :
    condH h x z + condH h y (x ⊔ z) =
    condH h y z + condH h x (y ⊔ z) := by
  rw [← condH_chain, ← condH_chain, sup_comm]

/-- Loss in the individual mask, paid by the conditional entropy of the
second output. The latter can be summed without a factor of |I|. -/
theorem mask_bound (sh : Shannon h) {m d w : L}
    (xm : condH h x m = 0) (dw : condH h d (w ⊔ x) = 0) (dv : d ≤ v) :
    condH h w (x ⊔ v) + condH h d m ≤ h w := by
  have a := sh.cdecr (sup_le_sup dv (le_refl x)) w
  rw [sup_comm v x] at a
  linarith [given_fd sh xm d, condH_swap h d w x, sh.cond_le w x]

theorem local_bound (sh : Shannon h) {m d w : L}
    (xm : condH h x m = 0) (dw : condH h d (w ⊔ x) = 0) (dv : d ≤ v)
    (vy : v ≤ y) (wy : condH h w y = 0) :
    condH h x y + condH h w v + condH h d m ≤ h x + h w := by
  have a : condH h (w ⊔ v) y = 0 := by
    linarith [sh.csub w v y, condH_zero h vy, sh.condH_nonneg (w ⊔ v) y]
  linarith [given_fd sh a x, condH_swap h w x v, sh.cond_le x v,
    mask_bound sh xm dw dv]

variable [Fintype I]

/-- I indexes the index-graph vertices. M,P are the independent sources.
The local mask at i may use all of P. The first decoder is allowed all
masks and P, so these hypotheses also hold for the ordinary butterfly. -/
structure Butterfly (h : L → ℝ) (S : I → Finset I) (M P B : L) (X W D : I → L)
    (k : ℝ) : Prop where
  independent : mi h M P = 0
  source : ∀ i, condH h (X i) M = 0
  broadcast : condH h B (univ.sup X) = 0
  mask : ∀ i, condH h (W i) ((S i).sup X ⊔ (B ⊔ P)) = 0
  second : ∀ i, condH h (D i) (W i ⊔ X i) = 0
  firstDec : condH h M (univ.sup W ⊔ P) = 0
  secondDec : condH h P (univ.sup D) = 0
  capX : ∀ i, h (X i) ≤ 1
  capW : ∀ i, h (W i) ≤ 1
  capD : ∀ i, h (D i) ≤ 1
  capB : h B ≤ k

namespace Butterfly

variable {S : I → Finset I} {M P B : L} {X W D : I → L} {k : ℝ}
variable (c : Butterfly h S M P B X W D k) (sh : Shannon h)
include c sh

theorem d_upper : h (univ.sup D) ≤ Fintype.card I := by
  have a := Index.cond_sup_sum sh univ D ⊥
  simp only [condH, sup_bot_eq, sh.empty, sub_zero] at a
  exact a.trans (by simpa using sum_le_sum (s:=univ) (fun i _ => c.capD i))

theorem m_lower : h M + h P - Fintype.card I ≤
    condH h M (P ⊔ univ.sup D) := by
  have a := c.independent
  have b := c.secondDec
  have d := c.d_upper sh
  have e := sh.mono (show M ⊔ P ≤ M ⊔ (P ⊔ univ.sup D) from sup_le_sup le_rfl le_sup_left)
  unfold mi at a
  unfold condH at b ⊢
  linarith

theorem d_lower : h P ≤ condH h (univ.sup D) M := by
  have a := c.independent
  have e : condH h P (univ.sup D ⊔ M) = 0 := by
    linarith [sh.cdecr (le_sup_left : univ.sup D ≤ univ.sup D ⊔ M) P,
      c.secondDec, sh.condH_nonneg P (univ.sup D ⊔ M)]
  have b := get_fd sh e
  unfold mi at a
  unfold condH at b
  rw [sup_comm P M] at b
  unfold condH
  linarith

theorem w_lower : h M + h P - Fintype.card I ≤
    condH h (univ.sup W) (P ⊔ univ.sup D) := by
  refine (c.m_lower sh).trans (get_fd sh ?_)
  have e := sh.cdecr (show univ.sup W ⊔ P ≤ univ.sup W ⊔ (P ⊔ univ.sup D)
    from sup_le_sup le_rfl le_sup_left) M
  linarith [c.firstDec, sh.condH_nonneg M (univ.sup W ⊔ (P ⊔ univ.sup D))]

theorem w_from_x : condH h (univ.sup W) (univ.sup X ⊔ (P ⊔ univ.sup D)) = 0 := by
  let A := univ.sup X ⊔ (P ⊔ univ.sup D)
  have b : condH h B A ≤ 0 := sh.charge (le_of_eq c.broadcast) le_sup_left
  have m : ∀ i, condH h (W i) A ≤ 0 := by
    intro i
    have r : (S i).sup X ⊔ (B ⊔ P) ≤ B ⊔ A := by
      refine sup_le ?_ (sup_le le_sup_left ?_)
      · exact ((sup_mono (subset_univ (S i))).trans le_sup_left).trans le_sup_right
      · exact (le_sup_left.trans le_sup_right).trans le_sup_right
    have a := sh.charge (le_of_eq (c.mask i)) r
    linarith [sh.via (W i) B A]
  have e : (∑ i, condH h (W i) A) ≤ 0 := sum_nonpos (fun i _ => m i)
  exact le_antisymm ((Index.cond_sup_sum sh univ W A).trans e) (sh.condH_nonneg _ _)

theorem joint_lower : h M + h P - Fintype.card I - k ≤
    condH h (univ.sup X) (B ⊔ (P ⊔ univ.sup D)) := by
  have b := c.w_lower sh
  have a := get_fd sh (c.w_from_x sh)
  linarith [sh.via (univ.sup X) B (P ⊔ univ.sup D), sh.cond_le B (P ⊔ univ.sup D), c.capB]

theorem cost_upper :
    (∑ i, condH h (X i) ((S i).sup X ⊔ (B ⊔ (P ⊔ univ.sup D)))) ≤
    3 * Fintype.card I - h M - 2 * h P := by
  let V := P ⊔ univ.sup D
  have each : ∀ i, condH h (X i) ((S i).sup X ⊔ (B ⊔ V)) +
      condH h (W i) V + condH h (D i) M ≤ 2 := by
    intro i
    have dv : D i ≤ V := (le_sup (f:=D) (mem_univ i)).trans le_sup_right
    have vy : V ≤ (S i).sup X ⊔ (B ⊔ V) := le_sup_right.trans le_sup_right
    have wy : condH h (W i) ((S i).sup X ⊔ (B ⊔ V)) = 0 := by
      exact le_antisymm (sh.charge (le_of_eq (c.mask i))
        (sup_le_sup le_rfl (sup_le_sup le_rfl le_sup_left))) (sh.condH_nonneg _ _)
    linarith [local_bound sh (c.source i) (c.second i) dv vy wy, c.capX i, c.capW i]
  have a := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at a
  dsimp only [V] at a
  linarith [Index.cond_sup_sum sh univ D M, Index.cond_sup_sum sh univ W (P ⊔ univ.sup D),
    c.w_lower sh, c.d_lower sh]

/-- In the graph support identity, the objective H(X | B,V) minus the
sum of conditional costs is at least n−k−2d−3e, where n=|I| and d,e are
the two source rate deficits from their respective cut capacities. -/
theorem quantitative :
    (Fintype.card I : ℝ) - k - 2 * ((Fintype.card I : ℝ) - h M)
       - 3 * ((Fintype.card I : ℝ) - h P) ≤
    condH h (univ.sup X) (B ⊔ (P ⊔ univ.sup D)) -
      ∑ i, condH h (X i) ((S i).sup X ⊔ (B ⊔ (P ⊔ univ.sup D))) := by
  linarith [c.joint_lower sh, c.cost_upper sh]

end Butterfly
end Amplify.Capacity
