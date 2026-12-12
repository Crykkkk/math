import Amplify.UCCheck

/-!
One recursively enumerable language of synchronized words per dimension.
A certificate supplies a program, a rational vector code, and a time bound.
The word itself is checked only by primitive-recursive integer arithmetic.
-/
noncomputable section
namespace Amplify.U.Select
open Nat.Partrec (Code)
open Cert

variable {d : ℕ}

namespace Cert

/-- Existential projection of a primitive-recursive relation. -/
theorem exists_re {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {p : α × β → Prop} (hp : PrimrecPred p) :
    REPred fun a => ∃ b, p (a,b) := by
  classical
  let read := fun n : ℕ => (Encodable.decode n : Option β).getD default
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  let test := fun (a : α) (n : ℕ) => if p (a,read n) then some () else none
  have ht : Primrec₂ test := Primrec₂.mk
    (Primrec.ite (hp.comp (Primrec.fst.pair (hr.comp Primrec.snd)))
      (Primrec.const (some ())) (Primrec.const none))
  refine (Partrec.rfindOpt ht.to_comp).dom_re.of_eq ?_
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n,y,h⟩
    refine ⟨read n,?_⟩
    by_contra e
    simp [test,e] at h
  · rintro ⟨b,hb⟩
    exact ⟨Encodable.encode b,(),by simp [test,read,hb]⟩

def program (i : ℕ) : Code := Denumerable.ofNat Code i

/-- Use the encoding attached to the chosen primitive-recursive structure.
For a finite product, other Encodable instances may also be available. -/
def serial {α : Type} [Primcodable α] (x : α) : ℕ := Encodable.encode x

def accepts (i : ℕ) (x : RatCode d) : Prop := ((program i).eval (serial x)).Dom

def Check (z : List (Letter (Fin d)) × ℕ × RatCode d × ℕ) : Prop :=
  Valid z.1 z.2.1 z.2.2.1 ∧
    Code.evaln z.2.2.2 (program z.2.1) (serial z.2.2.1) ≠ none

theorem check_pr (d : ℕ) : PrimrecPred (Check (d:=d)) := by
  have hx : Primrec fun z : List (Letter (Fin d)) × ℕ × RatCode d × ℕ => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hi : Primrec fun z : List (Letter (Fin d)) × ℕ × RatCode d × ℕ => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hk : Primrec fun z : List (Letter (Fin d)) × ℕ × RatCode d × ℕ => z.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (valid_pr Primrec.fst hi hx).and (PrimrecPred.not (Primrec.eq.comp
    (Code.primrec_evaln.comp ((hk.pair ((Primrec.ofNat Code).comp hi)).pair
      (Primrec.encode.comp hx))) (Primrec.const none)))

theorem indexAux {α : Type} [Primcodable α] (P : α → Prop) (h : REPred P) :
    ∃ i, ∀ x, ((program i).eval (serial x)).Dom ↔ P x := by
  unfold REPred Partrec at h
  obtain ⟨c,hc⟩ := Code.exists_code.mp h
  refine ⟨Encodable.encode c,fun x => ?_⟩
  simp only [program,Denumerable.ofNat_encode,hc]
  simp [serial,Part.assert]

theorem index (P : RatCode d → Prop) (h : REPred P) :
    ∃ i, ∀ x, accepts i x ↔ P x := indexAux P h

end Cert

/-- This one language simultaneously represents all c.e. rational ray families. -/
def universalLanguage (d : ℕ) (w : List (Letter (Fin d))) : Prop :=
  ∃ i x, Valid w i x ∧ accepts i x

theorem universal_re (d : ℕ) : REPred (universalLanguage d) := by
  refine (exists_re (check_pr d)).of_eq ?_
  intro w
  constructor
  · rintro ⟨⟨i,x,k⟩,hv,ht⟩
    refine ⟨i,x,hv,?_⟩
    change Code.evaln k (program i) (serial x) ≠ none at ht
    cases e : Code.evaln k (program i) (serial x) with
    | none => exact False.elim (ht e)
    | some y => exact Part.dom_iff_mem.mpr ⟨y,Code.evaln_sound e⟩
  · rintro ⟨i,x,hv,ht⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ht
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hy
    refine ⟨(i,x,k),hv,?_⟩
    change Code.evaln k (program i) (serial x) ≠ none
    rw [Option.mem_def.mp hk]
    simp

theorem universal_tagged (d : ℕ) : Tagged (universalLanguage d) := by
  rintro w ⟨i,x,hv,_⟩
  exact ⟨i,valid_marks hv⟩

end Amplify.U.Select
