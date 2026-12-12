import Amplify.ModelTM
import Mathlib.Computability.TMToPartrec

/-! A fixed finite TM0 interpreter for the halting problem. -/
namespace Amplify
namespace RecBridge
open Turing Turing.PartrecToTM2

instance stackIndex : Fintype K' :=
  ⟨{.main, .rev, .aux, .stack}, by intro k; cases k <;> simp⟩

abbrev Alphabet := TM2to1.Γ' K' (fun _ => Γ')

def word (v : List ℕ) : List Alphabet :=
  TM2to1.trInit (Γ := fun _ => Γ') .main (trList v)

def codeword (c : Nat.Partrec.Code) : List Alphabet := word [Encodable.encode c]

theorem from_code (c : ToPartrec.Code) :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ∀ v, (modelTM0 P (word v)).Stops ↔ (c.eval v).Dom := by
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  let m : Λ' → TM2.Stmt (K := K') (fun _ => Γ') Λ' (Option Γ') := tr
  let p := TM2to1.tr m
  let t := TM1to0.tr p
  let S := TM1to0.trStmts p (TM2to1.trSupp m (codeSupp c .halt))
  have hs : TM0.Supports t (↑S : Set _) :=
    TM1to0.tr_supports p (TM2to1.tr_supports m (tr_supports c .halt))
  letI : Inhabited S := ⟨⟨default,hs.1⟩⟩
  refine ⟨S,inferInstance,inferInstance,Post.shrink t S hs,fun v => ?_⟩
  refine (modelSupportedTM0_stops t S hs (word v)).trans ?_
  rw [show t = TM1to0.tr p from rfl, TM1to0.tr_eval]
  refine (TM2to1.tr_eval_dom m K'.main (trList v)).trans ?_
  have ini : (TM2.init K'.main (trList v) :
      TM2.Cfg (K := K') (fun _ => Γ') Λ' (Option Γ')) =
      PartrecToTM2.init c v := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  change (Turing.eval (TM2.step tr) (TM2.init K'.main (trList v))).Dom ↔ _
  rw [ini, PartrecToTM2.tr_eval]
  rfl

theorem from_partrec {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ∀ n, (modelTM0 P (word [n])).Stops ↔ (f n).Dom := by
  obtain ⟨c,hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  obtain ⟨L,fin,inh,P,hp⟩ := from_code c
  refine ⟨L,fin,inh,P,fun n => ?_⟩
  rw [hp]
  have eq := hc ⟨[n],rfl⟩
  change c.eval [n] = _ at eq
  rw [eq]
  rfl

theorem universal :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ∀ c : Nat.Partrec.Code, (modelTM0 P (codeword c)).Stops ↔ (c.eval 0).Dom := by
  let f := fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code n).eval 0
  have hf : Partrec f :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨L,fin,inh,P,hp⟩ := from_partrec hf
  refine ⟨L,fin,inh,P,fun c => ?_⟩
  rw [codeword,hp]
  simp [f]

theorem halting_source :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ¬ ComputablePred (fun c : Nat.Partrec.Code => (modelTM0 P (codeword c)).Stops) := by
  obtain ⟨L,fin,inh,P,hp⟩ := universal
  exact ⟨L,fin,inh,P,fun h => ComputablePred.halting_problem 0 (h.of_eq hp)⟩

theorem nonhalting_source :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ¬ REPred (fun c : Nat.Partrec.Code => ¬ (modelTM0 P (codeword c)).Stops) := by
  obtain ⟨L,fin,inh,P,hp⟩ := universal
  exact ⟨L,fin,inh,P,fun h =>
    ComputablePred.halting_problem_not_re 0 (h.of_eq fun c => not_congr (hp c))⟩

end RecBridge
end Amplify
