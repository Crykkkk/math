import Amplify.FixedUnary

/-!
A partial-recursive predicate on finite-alphabet words can be run by a
fixed two-stack machine on a sequence of nonempty bounded blocks.
The extra leading one is supplied by the control, even on the empty input.
-/
noncomputable section
namespace Amplify.U
open Turing Turing.PartrecToTM2 RecBridge

namespace Source

def binary : Bool → Γ'
  | false => .bit0
  | true => .bit1

def positive : List Bool → PosNum
  | [] => .one
  | false :: l => (positive l).bit0
  | true :: l => (positive l).bit1

theorem tr_positive (l : List Bool) :
    trPosNum (positive l) = l.map binary ++ [Γ'.bit1] := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [positive, trPosNum, binary, ih]

def symbol (b : Bool) : Alphabet := put (binary b)

theorem symbol_inj : Function.Injective symbol := by
  intro a b h
  have e := congrArg (fun x : Alphabet => x.2 K'.main) h
  cases a <;> cases b <;> simp [symbol, binary, put] at e ⊢

variable {B : Type} [Primcodable B]

def letter (b : B) : List Bool := List.replicate (Encodable.encode b) false ++ [true]

def block (b : B) : List Alphabet := (letter b).map symbol

theorem code_cancel (n m : ℕ) (l t : List Bool)
    (h : List.replicate n false ++ true :: l = List.replicate m false ++ true :: t) :
    n = m ∧ l = t := by
  induction n generalizing m with
  | zero => cases m <;> simp [List.replicate_succ] at h ⊢; exact h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      simp [List.replicate_succ] at h
      simpa using ih m h

theorem letters_inj : Function.Injective (List.flatMap (letter (B:=B))) := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons a t => simp [letter] at h
  | cons a s ih =>
    intro t h
    cases t with
    | nil => simp [letter] at h
    | cons b t =>
      rw [List.flatMap_cons, List.flatMap_cons, letter, letter, List.append_assoc,
        List.append_assoc, List.singleton_append, List.singleton_append] at h
      obtain ⟨e,r⟩ := code_cancel _ _ _ _ h
      rw [Encodable.encode_injective e, ih r]

theorem block_inj : Function.Injective (block (B:=B)) := by
  intro a b h
  apply Encodable.encode_injective
  simpa [block,letter] using congrArg List.length h

def payload (w : List B) : List Alphabet :=
  marker :: Fixed.bit :: w.reverse.flatMap block

theorem payload_inj : Function.Injective (payload (B:=B)) := by
  intro s t h
  have he : (s.reverse.flatMap letter).map symbol = (t.reverse.flatMap letter).map symbol := by
    simpa [payload,block,List.map_flatMap] using h
  have e := letters_inj ((List.map_injective_iff.mpr symbol_inj) he)
  simpa using congrArg List.reverse e

theorem payload_word (w : List B) : ∃ n, word [n] = payload w := by
  let u := w.reverse.flatMap letter
  refine ⟨((Num.pos (positive u.reverse)) : ℕ), ?_⟩
  rw [word_singleton, trNat, Num.of_to_nat, trNum, tr_positive]
  simp [payload,Fixed.bit,u,List.map_flatMap,Function.comp_def]
  rfl

variable [Fintype B]

theorem payload_primrec : Primrec (payload (B:=B)) := by
  have hp : Primrec₂ (fun (_ : List B) (b : B) => block b) :=
    Primrec₂.mk ((finite_primrec block).comp Primrec.snd)
  exact Primrec.list_cons.comp (Primrec.const marker)
    (Primrec.list_cons.comp (Primrec.const Fixed.bit)
      (Primrec.list_flatMap Primrec.list_reverse hp))

def unpack (m : ℕ) : List B := (Encodable.decode m : Option (List B)).getD []

open Classical in
def seek (B : Type) [Primcodable B] (n m : ℕ) : Option (List B) :=
  if payload (unpack (B:=B) m) = word [n] then some (unpack m) else none

theorem seek_primrec : Primrec₂ (seek B) := by
  classical
  have hp : Primrec (unpack (B:=B)) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  exact Primrec₂.mk (Primrec.ite
    (Primrec.eq.comp ((payload_primrec.comp hp).comp Primrec.snd)
     (word_primrec.comp Primrec.fst))
    (Primrec.option_some.comp (hp.comp Primrec.snd)) (Primrec.const none))

omit [Fintype B] in
theorem seek_correct {n : ℕ} {w : List B} (h : word [n] = payload w) :
    Nat.rfindOpt (seek B n) = Part.some w := by
  classical
  have hd : (Nat.rfindOpt (seek B n)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Encodable.encode w, w, by simp [seek,unpack,h]⟩
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨m,e⟩ := Nat.rfindOpt_spec hv
  by_cases hm : payload (unpack (B:=B) m) = word [n]
  · have hw := payload_inj (hm.trans h)
    have ev : w = v := by simpa [seek,hm,hw,h] using e
    rw [ev]
    exact Part.eq_some_iff.mpr hv
  · simp [seek,hm] at e

theorem source_TM (D : List B → Prop) (h : REPred D) :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ∀ w, D w ↔ (TM0.eval P (payload w)).Dom := by
  unfold REPred at h
  have hrun := (Partrec.rfindOpt (seek_primrec (B:=B)).to_comp).bind
    (g:=fun _ w => Part.assert (D w) (fun _ => Part.some ())) (h.comp Computable.snd)
  have hf := hrun.map (g:=fun _ _ => (0:ℕ)) (Computable₂.mk (Computable.const 0))
  obtain ⟨L,fin,inh,P,hp⟩ := from_partrec hf
  refine ⟨L,fin,inh,P,fun w => ?_⟩
  obtain ⟨n,en⟩ := payload_word w
  rw [← en, ← modelTM0_stops, hp, seek_correct en, Part.bind_some]
  simp [Part.assert]

theorem computer_input {L : Type} [Inhabited L] (P : TM0.Machine Alphabet L)
    (R : List Alphabet) :
    (Turing.eval (Fixed.computer P).raw (Post.cfg (Fixed.computer P).init [] R)).Dom ↔
    (TM0.eval P (marker :: Fixed.bit :: R)).Dom := by
  let y := Post.cfg (Q:=Fixed.ctl L) (.normal default marker) [] (Fixed.bit :: R)
  have h : (Fixed.computer P).raw (Post.cfg (Fixed.computer P).init [] R) = some y :=
    Post.go_left (M:=Fixed.computer P) (q:=(Fixed.computer P).init) (q':=.normal default marker)
      (L:=[]) (R:=R) (b:=Fixed.bit) rfl
  have start : Post.represents [marker,Fixed.bit]
      (TM0.init (marker :: Fixed.bit :: R) : TM0.Cfg Alphabet L) y :=
    ⟨default,marker,[],Fixed.bit::R,rfl,rfl⟩
  rw [Turing.reaches_eval (Relation.ReflTransGen.single h)]
  exact Turing.tr_eval_dom (Post.respects P [marker,Fixed.bit]) start

theorem machine_on_blocks (D : List B → Prop) (h : REPred D) :
    ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q Alphabet),
      ∀ w, D w ↔ (Turing.eval M.raw (Post.cfg M.init [] (w.reverse.flatMap block))).Dom := by
  obtain ⟨L,fin,inh,P,hp⟩ := source_TM D h
  refine ⟨Fixed.ctl L,inferInstance,Fixed.computer P,fun w => ?_⟩
  rw [computer_input]
  exact hp w

end Source
end Amplify.U
