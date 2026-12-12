import Amplify.ModelInput
import Amplify.Hardness

/-! A constant-size machine with unary input. The trailing sentinel in the
list program becomes the initial marker and a single extra bit on tape. -/
noncomputable section
namespace Amplify.Fixed
open Turing Turing.PartrecToTM2 RecBridge ToPartrec

def unary (n : ℕ) : List ℕ := List.replicate n 0 ++ [1]

def countStep : ToPartrec.Code :=
  .comp (.case (.cons .succ (.cons .succ (.comp .tail .tail)))
    (.comp .zero' (.comp .head .tail))) (.cons (.comp .head .tail) .id)

theorem count_run (n k : ℕ) :
    (ToPartrec.Code.fix countStep).eval (k :: unary n) = Part.some [k+n] := by
  rw [ToPartrec.Code.fix_eval]
  induction n generalizing k with
  | zero =>
    apply Part.eq_some_iff.mpr
    apply PFun.fix_stop
    simp [countStep,unary,List.headI]
  | succ n ih =>
    have step : Sum.inr ((k+1) :: unary n) ∈
        (countStep.eval (k :: unary (n+1))).map (fun v =>
          if v.headI = 0 then Sum.inl v.tail else Sum.inr v.tail) := by
      rw [show unary (n+1) = 0 :: unary n by simp [unary,List.replicate_succ]]
      simp [countStep,List.headI]
    rw [PFun.fix_fwd_eq step, ih, show k+1+n=k+(n+1) by omega]

def marked := put Γ'.cons
def bit := put Γ'.bit1

theorem unary_word (n : ℕ) :
    word (unary n) = marker :: bit :: List.replicate n marked := by
  have h : trList (unary n) = List.replicate n Γ'.cons ++ [Γ'.bit1, Γ'.cons] := by
    induction n with
    | zero => simp [unary,trNat,trNum,trPosNum]
    | succ n ih =>
      rw [show unary (n+1) = 0 :: unary n by simp [unary,List.replicate_succ]]
      simp [ih,List.replicate_succ]
  simp [word, h, TM2to1.trInit, marker, bit, marked, put]

theorem unary_TM :
    ∃ (L : Type) (_ : Fintype L) (_ : Inhabited L) (P : TM0.Machine Alphabet L),
      ∀ n, (TM0.eval P (marker :: bit :: List.replicate n marked)).Dom ↔
        ((Denumerable.ofNat Nat.Partrec.Code (n-1)).eval 0).Dom := by
  let f := fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code (n-1)).eval 0
  have hf : Partrec f :=
    Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat _).comp ((Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp))
      (Computable.const 0)
  obtain ⟨c,hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  obtain ⟨L,fin,inh,P,hp⟩ :=
    from_code (.comp c (.comp (.fix countStep) .zero'))
  refine ⟨L,fin,inh,P,fun n => ?_⟩
  rw [← unary_word, ← modelTM0_stops, hp]
  have eq := hc ⟨[n],rfl⟩
  change c.eval [n] = _ at eq
  simp only [ToPartrec.Code.comp_eval, ToPartrec.Code.zero'_eval, pure_bind, count_run,
    zero_add]
  rw [Part.bind_eq_bind, Part.bind_some, eq]
  rfl

variable {Q A : Type}

/-- Evaluate on n copies of a single letter in the right stack. -/
def input (M : Machine Q A) (a : A) (n : ℕ) :=
  Post.cfg M.init [] (List.replicate n a)

def StopsOn (M : Machine Q A) (a : A) (n : ℕ) : Prop :=
  (Turing.eval M.raw (input M a n)).Dom

abbrev ctl (L : Type) := Post.Control Alphabet L [marker,bit]

def computer {L : Type} [Inhabited L] (P : TM0.Machine Alphabet L) :
    Machine (ctl L) Alphabet := modelTM0 P [marker,bit]

theorem computer_correct {L : Type} [Inhabited L] (P : TM0.Machine Alphabet L) (n : ℕ) :
    StopsOn (computer P) marked n ↔
    (TM0.eval P (marker :: bit :: List.replicate n marked)).Dom := by
  let R := List.replicate n marked
  let y := Post.cfg (Q:=ctl L) (.normal default marker) [] (bit :: R)
  have h : (computer P).raw (input (computer P) marked n) = some y :=
    Post.go_left (M:=computer P) (q:=(computer P).init) (q':=.normal default marker)
      (L:=[]) (R:=R) (b:=bit) rfl
  have start : Post.represents [marker,bit]
      (TM0.init (marker :: bit :: R) : TM0.Cfg Alphabet L) y :=
    ⟨default,marker,[],bit::R,rfl,rfl⟩
  rw [StopsOn, Turing.reaches_eval (Relation.ReflTransGen.single h)]
  exact Turing.tr_eval_dom (Post.respects P [marker,bit]) start

def Fresh (M : Machine Q A) : Prop :=
  ∀ r a, M.action r = some a → a.q ≠ M.init

theorem computer_fresh {L : Type} [Inhabited L] (P : TM0.Machine Alphabet L) :
    Fresh (computer P) := by
  rintro ⟨q,top⟩ a h
  cases q with
  | normal s x =>
    cases e : P s x with
    | none => simp [Machine.action, computer, modelTM0, Post.instr, e] at h
    | some p =>
      rcases p with ⟨s',stmt⟩
      cases stmt with
      | move d =>
        cases d <;> simp [Machine.action, computer, modelTM0, Post.instr, e] at h <;>
          subst a <;> exact fun h => nomatch h
      | write b =>
        simp [Machine.action, computer, modelTM0, Post.instr, e] at h
        subst a
        exact fun h => nomatch h
  | back =>
    simp [Machine.action, computer, modelTM0, Post.instr] at h
    subst a
    exact fun h => nomatch h
  | load k =>
    have he : k = ⟨0,by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst k
    simp [Machine.action,computer,modelTM0,Post.instr] at h
    subst a
    exact fun h => nomatch h

theorem unary_source :
    ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (M : Machine Q A) (a : A),
      Fresh M ∧ ∀ c : Nat.Partrec.Code,
      StopsOn M a (Encodable.encode c + 1) ↔ (c.eval 0).Dom := by
  obtain ⟨L,fin,inh,P,hp⟩ := unary_TM
  refine ⟨ctl L,Alphabet,inferInstance,inferInstance,computer P,marked,computer_fresh P,?_⟩
  intro c
  rw [computer_correct,hp]
  simp
end Amplify.Fixed
