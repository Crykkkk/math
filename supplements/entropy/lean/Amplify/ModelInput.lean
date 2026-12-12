import Amplify.ModelRec

/-!
The universal interpreter receives a primitive-recursively constructed word.
This turns its source result into non-enumerability on ordinary finite words.
-/
noncomputable section
namespace Amplify.RecBridge
open Turing Turing.PartrecToTM2

instance alphaPrim : Primcodable Alphabet :=
  Primcodable.ofEquiv _ (Fintype.equivFin Alphabet)

local instance : Primcodable Γ' := Primcodable.ofEquiv _ (Fintype.equivFin Γ')

/-- A lookup table on a fixed finite set can be compiled by cases. -/
theorem finite_primrec {α β : Type} [Fintype α] [Primcodable α] [Primcodable β]
    [Inhabited β] (f : α → β) : Primrec f := by
  classical
  have tab (s : Finset α) : Primrec fun x => if x ∈ s then f x else default := by
    induction s using Finset.induction_on with
    | empty => simpa using (Primrec.const (α := α) (default : β))
    | insert a s _ ih =>
      refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const a))
        (Primrec.const (f a)) ih).of_eq ?_
      intro x
      by_cases e : x = a
      · subst x; simp
      · simp [e]
  simpa using tab Finset.univ

/-- Little-endian binary increment with the empty list representing zero. -/
def inc : List Γ' → List Γ'
  | [] => [.bit1]
  | b::t => if b = .bit1 then .bit0 :: inc t else .bit1 :: t

theorem inc_pos (p : PosNum) : inc (trPosNum p) = trPosNum (p.succ) := by
  induction p with
  | one => rfl
  | bit0 p _ => rfl
  | bit1 p ih => simp [trPosNum, PosNum.succ, inc, ih]

theorem inc_nat (n : ℕ) : inc (trNat n) = trNat (n+1) := by
  have e : ((n+1 : ℕ) : Num) = (n : Num).succ := by
    apply Num.to_nat_inj.mp
    rw [Num.to_of_nat, Num.cast_succ, Num.to_of_nat]
  unfold trNat
  rw [e]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact inc_pos p

theorem inc_primrec : Primrec inc := by
  let step := fun (_ : List Γ') (p : Γ' × List Γ' × List Γ') =>
    if p.1 = .bit1 then Γ'.bit0 :: p.2.2 else Γ'.bit1 :: p.2.1
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const Γ'.bit1))
      (Primrec.list_cons.comp (Primrec.const Γ'.bit0)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_cons.comp (Primrec.const Γ'.bit1)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.list_rec Primrec.id (Primrec.const [Γ'.bit1]) hs).of_eq ?_
  intro l
  change List.recOn (motive := fun _ => List Γ') l [Γ'.bit1]
    (fun b t z => if b = Γ'.bit1 then Γ'.bit0 :: z else Γ'.bit1 :: t) = _
  induction l with
  | nil => rfl
  | cons b l ih => simp [inc, ih] at *

theorem trNat_primrec : Primrec trNat := by
  have step : Primrec₂ fun (_ : ℕ) => inc :=
    Primrec₂.mk (inc_primrec.comp Primrec.snd)
  refine (Primrec.nat_rec₁ ([] : List Γ') step).of_eq ?_
  intro n
  induction n with
  | zero => exact trNat_zero.symm
  | succ n ih =>
    exact (congrArg inc ih).trans (inc_nat n)

def put (b : Γ') : Alphabet :=
  (false, Function.update (fun _ => none) K'.main (some b))

def marker : Alphabet := (true,(put Γ'.cons).2)

theorem word_singleton (n : ℕ) :
    word [n] = marker :: (trNat n).reverse.map put := by
  simp [word, trList, TM2to1.trInit, marker, put]

theorem word_primrec : Primrec fun n => word [n] := by
  have hput : Primrec₂ fun (_ : ℕ) => put :=
    Primrec₂.mk ((finite_primrec put).comp Primrec.snd)
  refine (Primrec.list_cons.comp (Primrec.const marker)
    (Primrec.list_map (Primrec.list_reverse.comp trNat_primrec) hput)).of_eq ?_
  exact fun n => (word_singleton n).symm

theorem codeword_primrec : Primrec codeword :=
  word_primrec.comp Primrec.encode

theorem nonhalting_words :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ¬ REPred (fun w : List Alphabet => ¬ (modelTM0 P w).Stops) := by
  obtain ⟨L,fin,inh,P,hp⟩ := nonhalting_source
  refine ⟨L,fin,inh,P,fun h => hp ?_⟩
  unfold REPred at h ⊢
  exact h.comp codeword_primrec.to_comp

end Amplify.RecBridge
