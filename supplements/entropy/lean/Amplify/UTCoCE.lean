import Amplify.UTDetect

/-! The representation by forbidden prefixes is effectively equivalent
to listing every closed dyadic cube disjoint from the compact set.
In particular the list of all marked fibers is uniformly effective. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Select.Cert
open Nat.Partrec (Code)
namespace BoxTest
variable {J A : Type} [Fintype J] [Primcodable (J → Bool)] [Primcodable A]

omit [Fintype J] in
theorem blocked_pr {i t : A → ℕ} {v : A → Seq J}
    (hi : Primrec i) (ht : Primrec t) (hv : Primrec v) :
    PrimrecPred (fun x => blocked (i x) (t x) (v x)) := by
  have p : PrimrecRel (fun u : Seq J => fun a : ℕ × ℕ =>
      Code.evaln a.2 (program a.1) (serial u) ≠ none) := by
    have a : Primrec (fun x : Seq J × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
    have b : Primrec (fun x : Seq J × ℕ × ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
    exact (Primrec.eq.comp (Code.primrec_evaln.comp
      ((b.pair ((Primrec.ofNat Code).comp a)).pair (Primrec.encode.comp Primrec.fst)))
      (Primrec.const none)).not
  exact p.exists_mem_list.comp ((initial_pr _).comp hv) (hi.pair ht)

theorem test_pr {i n t : A → ℕ} {w : A → Seq J}
    (hi : Primrec i) (hw : Primrec w) (hn : Primrec n) (ht : Primrec t) :
    PrimrecPred (fun x => test (i x) (w x) (n x) (t x)) := by
  have p : PrimrecRel (fun v : Seq J => fun x : A =>
      ¬overlaps (w x) v ∨ blocked (i x) (t x) v) :=
    (overlaps_pr (hw.comp Primrec.snd) Primrec.fst).not.or
      (blocked_pr (hi.comp Primrec.snd) (ht.comp Primrec.snd) Primrec.fst)
  exact p.forall_mem_list.comp ((level_pr _).comp hn) Primrec.id

theorem uniform_re {i : A → ℕ} {w : A → Seq J} (hi : Primrec i) (hw : Primrec w) :
    REPred (fun x => Disjoint (cube (w x)) (Body (ban (i x)))) := by
  have p : PrimrecPred (fun y : A × ℕ × ℕ => test (i y.1) (w y.1) y.2.1 y.2.2) :=
    test_pr (hi.comp Primrec.fst) (hw.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  apply (exists_re p).of_eq
  intro x
  rw [disjoint_iff]
  exact ⟨fun ⟨⟨n,t⟩,h⟩ => ⟨n,t,h⟩,fun ⟨n,t,h⟩ => ⟨(n,t),h⟩⟩

end BoxTest

theorem Body.disjoint_re {J : Type} [Fintype J] [Primcodable (J → Bool)]
    {D : List (J → Bool) → Prop} (h : REPred D) :
    REPred (fun w => Disjoint (cube w) (Body D)) := by
  obtain ⟨i,p⟩ := indexAux D h
  have e : BoxTest.ban (J:=J) i = D := funext fun w => propext (p w)
  rw [← e]
  exact BoxTest.uniform_re (Primrec.const i) Primrec.id

theorem indexed_uniform (d : ℕ) :
    REPred (fun x : ℕ × List (Fin d → Bool) => Disjoint (cube x.2) (indexed d x.1)) :=
  BoxTest.uniform_re Primrec.fst Primrec.snd

theorem indexed_re (d i : ℕ) : REPred (fun w => Disjoint (cube w) (indexed d i)) :=
  BoxTest.uniform_re (Primrec.const i) Primrec.id

theorem bank_re (d : ℕ) : REPred (fun w => Disjoint (cube w) (bank d)) :=
  Body.disjoint_re (universal_re d)

end Amplify.U.Stream
