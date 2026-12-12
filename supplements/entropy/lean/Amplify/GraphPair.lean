import Amplify.GraphQuery
import Amplify.ModelInput
import Amplify.Hardness

/-! A single pair of ordinary connected diameter-two graphs attached to
every machine. The final recursion-theoretic predicate is indexed by program
codes. No particular coding of adjacency matrices is used here. -/
noncomputable section
namespace Amplify.Graph.Query
open Classical CQ Spine Anchor

variable {ι : Type} [Fintype ι] (q r : CQ.Query ι)

def Pair := ∀ {T : Type} [Fintype T] [Nonempty T] (H : Simple T),
  hom (diagram q).raw.graph H ≤ hom (diagram r).raw.graph H

theorem pair_iff (hq : q.Safe) (hr : r.Safe) (vx : Nonempty q.Var) (vy : Nonempty r.Var) :
    Pair q r ↔ q.BagLe r := by
  constructor
  · intro h D _ db
    let w := writeDB db
    let d := (encode w).raw
    letI : Nonempty (V (Carrier (width ι) D (Record w))) := ⟨.inl 0⟩
    have e := h d.graph
    have x := proper q hq vx
    have y := proper r hr vy
    rw [encoded_count _ d (fun _ => True) ((diagram q).live x) ((diagram q).uses x),
      encoded_count _ d (fun _ => True) ((diagram r).live y) ((diagram r).uses y)] at e
    have f := Nat.le_of_mul_le_mul_left e (multiplier_pos _ _)
    unfold d at f
    rw [typed_eval,typed_eval,eval,eval] at f
    unfold w at f
    rw [read_write] at f
    exact f
  · intro h T _ _ H
    rw [split_count,split_count]
    apply Finset.sum_le_sum
    intro f _
    rw [Diagram.list_eval,Diagram.list_eval,eval,eval]
    exact h _

variable {Q A : Type} [Fintype Q] [Fintype A]

def Dominates (M : Machine Q A) := Pair (leftQuery M) (rightQuery M)

theorem machine_iff (M : Machine Q A) : Dominates M ↔ ¬ M.Stops := by
  let u : Label Q A := (false,.inl (.frame 0))
  have a : Nonempty (leftQuery M).Var := ⟨Sum.inl u⟩
  have b : Nonempty (rightQuery M).Var := ⟨Sum.inl ((Rooted.make (negTerms M)).root u)⟩
  exact (pair_iff _ _ (proper_queries M).1.1 (proper_queries M).2.1 a b).trans
    (ordinary_bag_iff M)

theorem geometry (M : Machine Q A) :
    DiameterTwo (diagram (leftQuery M)).raw.graph ∧
    DiameterTwo (diagram (rightQuery M)).raw.graph :=
  ⟨diameter _,diameter _⟩

open RecBridge

theorem program_complete :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : Turing.TM0.Machine RecBridge.Alphabet L),
      CoREComplete (fun c : Nat.Partrec.Code =>
        Dominates (modelTM0 P (codeword c))) := by
  obtain ⟨L,fin,inh,P,hP⟩ := universal
  refine ⟨L,fin,inh,P,?_⟩
  have e (c : Nat.Partrec.Code) : Dominates (modelTM0 P (codeword c)) ↔ Nonhalting c :=
    (machine_iff _).trans (not_congr (hP c))
  have eq := funext fun c => propext (e c)
  rw [eq]
  exact ⟨nonhalting_hard,(ComputablePred.halting_problem_re 0).of_eq
    (fun _ => not_not.symm)⟩

end Amplify.Graph.Query
