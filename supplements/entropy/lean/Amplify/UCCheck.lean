import Amplify.UCTags

/-! Primitive recursive verification of the two tags and all integer equations. -/
noncomputable section
namespace Amplify.U.Select.Cert
open Finset

variable {d : ℕ}

theorem pow2_pr : Primrec (fun n : ℕ => (2:ℕ)^n) := by
  have hs : Primrec₂ (fun (_ : ℕ) (r : ℕ) => r * 2) :=
    Primrec₂.mk (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2))
  refine (Primrec.nat_rec₁ 1 hs).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ,ih]

theorem number_pr (j : Option (Option (Fin d))) :
    Primrec fun w : List (Letter (Fin d)) => number w j := by
  let step := fun (_ : List (Letter (Fin d))) (t : Letter (Fin d) × ℕ × ℕ) =>
    (t.2.1 * 2, t.2.2 + if t.1 j then t.2.1 else 0)
  have hb : Primrec (fun b : Letter (Fin d) => b j) :=
    RecBridge.finite_primrec _
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    have hn : Primrec fun a : List (Letter (Fin d)) × Letter (Fin d) × ℕ × ℕ =>
        a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    exact (Primrec.nat_mul.comp hn (Primrec.const 2)).pair
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.ite
          (Primrec.eq.comp (hb.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
          hn (Primrec.const 0)))
  exact Primrec.snd.comp (Primrec.list_foldr Primrec.id (Primrec.const (1,0)) hs)

theorem get_pr (j : Fin d) : Primrec (fun x : RatCode d => x j) :=
  Primrec.fin_app.comp Primrec.id (Primrec.const j)

theorem prod_pr (s : Finset (Fin d)) :
    Primrec (fun x : RatCode d => ∏ l ∈ s, ((x l).2 + 1)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := RatCode d) (1:ℕ))
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp (get_pr j))) ih

theorem pos_pr (j : Fin d) : Primrec (fun x : RatCode d => pos x j) :=
  Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp (get_pr j)))
    (prod_pr (univ.erase j))

theorem neg_pr (j : Fin d) : Primrec (fun x : RatCode d => neg x j) :=
  Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp (get_pr j)))
    (prod_pr (univ.erase j))

theorem finite_all {α β : Type} [Primcodable α] [Fintype β] {p : α → β → Prop}
    (hp : ∀ j, PrimrecPred (fun a => p a j)) : PrimrecPred (fun a => ∀ j, p a j) := by
  classical
  have hi (s : Finset β) : PrimrecPred (fun a => ∀ j ∈ s, p a j) := by
    induction s using Finset.induction_on with
    | empty =>
      exact (Primrec.eq.comp (Primrec.const (α:=α) true) (Primrec.const true)).of_eq
        (fun _ => by simp)
    | insert j s _ ih => simpa using (hp j).and ih
  simpa using hi Finset.univ

theorem valid_pr {α : Type} [Primcodable α] {w : α → List (Letter (Fin d))}
    {i : α → ℕ} {x : α → RatCode d} (hw : Primrec w) (hi : Primrec i) (hx : Primrec x) :
    PrimrecPred (fun a => Valid (w a) (i a) (x a)) := by
  have hm := pow2_pr.comp (Primrec.list_length.comp hw)
  have hu := pow2_pr.comp (Primrec.succ.comp hi)
  have hv : Primrec fun a => ((2:ℕ)^(i a + 1))^2 :=
    (Primrec.nat_mul.comp hu hu).of_eq fun _ => (sq _).symm
  refine PrimrecPred.and (Primrec.eq.comp
    (Primrec.nat_mul.comp ((number_pr none).comp hw) hu) hm) ?_
  refine PrimrecPred.and (Primrec.eq.comp
    (Primrec.nat_mul.comp ((number_pr (some none)).comp hw) hv) hm) ?_
  apply finite_all
  intro j
  exact Primrec.eq.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) ((number_pr (some (some j))).comp hw))
      (Primrec.nat_mul.comp (Primrec.const 2) ((neg_pr j).comp hx)))
    (Primrec.nat_add.comp hm (Primrec.nat_mul.comp (Primrec.const 2) ((pos_pr j).comp hx)))

end Amplify.U.Select.Cert
