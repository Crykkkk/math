import Amplify.RankHard
import Amplify.ExtraCQConnected
import Amplify.GraphPair

/-! A single compiler and one universal machine. The valid cases agree
for all fields, all entropy laws, and the two finite database semantics.
The same interpreter also generates a pair of simple graphs. -/
noncomputable section
namespace Amplify
open CQ.Code

set_option maxHeartbeats 1600000 in
theorem simultaneous :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L)
      (P : Turing.TM0.Machine RecBridge.Alphabet L)
      (f : Nat.Partrec.Code → EncodedInequality),
    Primrec f ∧ Primrec (connectedCompile ∘ f) ∧ ∀ c,
      let M := modelTM0 P (RecBridge.codeword c)
      let w := connectedCompile (f c)
      (f c).WellFormed ∧ Restricted w ∧
      ((f c).Valid ↔ Nonhalting c) ∧
      (∀ (k : Type) [Field k], Rank.Valid k (f c) ↔ Nonhalting c) ∧
      (BagLe w ↔ Nonhalting c) ∧
      (SetLe w ↔ Nonhalting c) ∧
      (Gap8 w ↔ (c.eval 0).Dom) ∧
      (Graph.Query.Dominates M ↔ Nonhalting c) := by
  obtain ⟨L,fin,inh,P,hP⟩ := RecBridge.universal
  let p := postPresentation P
  let f := Raw.code p ∘ RecBridge.codeword
  have hp : Primrec f := (Raw.code_prim p).comp RecBridge.codeword_primrec
  refine ⟨L,fin,inh,P,f,hp,connectedCompile_primrec.comp hp,?_⟩
  intro c
  let M := modelTM0 P (RecBridge.codeword c)
  let w := connectedCompile (f c)
  have hw : (f c).WellFormed := Raw.code_wellFormed p (RecBridge.codeword c)
  have h : ¬ M.Stops ↔ Nonhalting c := not_congr (hP c)
  have v (n : Nonhalting c) : (f c).Valid := Raw.code_valid p (RecBridge.codeword c) (h.mpr n)
  have bag (n : Nonhalting c) : BagLe w := connectedCompile_valid _ hw (v n)
  have gap (e : (c.eval 0).Dom) : Gap8 w :=
    connectedCompile_exact _ hw (Raw.code_exact p (RecBridge.codeword c) ((hP c).mpr e))
  have s (t : SetLe w) : Nonhalting c := fun e => (gap e).not_set t
  exact ⟨hw,connectedCompile_shape _ hw,
    ⟨fun a => s (set_of_bag _ (connectedCompile_valid _ hw a)),v⟩,
    fun _ _ => (Rank.valid_iff p (RecBridge.codeword c)).trans h,
    ⟨fun b => s (set_of_bag _ b),bag⟩,⟨s,fun n => set_of_bag _ (bag n)⟩,
    ⟨fun g => Classical.byContradiction fun n => g.not_set (set_of_bag _ (bag n)),gap⟩,
    (Graph.Query.machine_iff M).trans h⟩

/-- Even on inputs where the two readings coincide, there is no
effective enumeration of all yes instances agreeing with them. -/
theorem consensus_hard (D : EncodedInequality → Prop)
    (yes : ∀ F, F.WellFormed → F.Valid → (∀ (k : Type) [Field k], Rank.Valid k F) → D F)
    (no : ∀ F, F.WellFormed → ¬ F.Valid → (∀ (k : Type) [Field k], ¬ Rank.Valid k F) → ¬ D F) :
    CoREHard D := by
  obtain ⟨L,fin,inh,P,f,hp,_,e⟩ := simultaneous
  refine ReductionCertificate.hardness (P:=D) hp ?_
  intro c
  obtain ⟨wf,_,v,r,_⟩ := e c
  exact ⟨fun d => Classical.byContradiction (fun n =>
    no _ wf (mt v.mp n) (fun k _ => mt (r k).mp n) d),
    fun n => yes _ wf (v.mpr n) (fun k _ => (r k).mpr n)⟩

end Amplify
