import Amplify.CQCodeDecision
import Amplify.CompilerRow

/-! A primitive-recursive verifier for a finite counterexample. -/
namespace Amplify.CQ.Code
open Primrec

private theorem readTable_prim {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (@readTable α _) := by
  let step (u : List (α × ℕ) × α) (p : (α × ℕ) × ℕ) :=
    if p.1.1 = u.2 then p.1.2 else p.2
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (fst.comp (fst.comp snd)) (snd.comp fst))
      (snd.comp (fst.comp snd)) (snd.comp snd)
  exact Primrec₂.mk (list_foldr fst (const 0) hs)

private theorem keys_prim : Primrec keys :=
  Raw.dedup_prim.comp (list_flatMap Primrec.id (Primrec₂.mk (snd.comp snd)))

private theorem assign_prim : Primrec₂ assign := by
  let step (a : ℕ × List ℕ) (p : ℕ × List Assignment) :=
    (List.range a.1).flatMap fun i => p.2.map fun y => (p.1,i)::y
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    apply list_flatMap (list_range.comp (fst.comp fst))
    apply Primrec₂.mk
    apply list_map (snd.comp (snd.comp fst))
    apply Primrec₂.mk
    exact list_cons.comp
      ((fst.comp (snd.comp (fst.comp fst))).pair (snd.comp fst)) snd
  apply Primrec₂.mk
  refine (list_foldr snd (const [[]]) hs).of_eq ?_
  rintro ⟨n,l⟩
  change l.foldr (fun v z => (List.range n).flatMap fun i => z.map fun y => (v,i)::y)
    [[]] = assign n l
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.foldr_cons,ih,assign]

private theorem limit_prim (b : Bool) : Primrec (limit b) := by
  cases b with
  | false => exact Primrec.id
  | true => exact nat_min.comp Primrec.id (const 1)

private theorem sum_prim : Primrec (fun l : List ℕ => l.sum) := by
  have hs : Primrec₂ (fun _ : List ℕ => fun p : ℕ × ℕ => p.1 + p.2) :=
    Primrec₂.mk (nat_add.comp (fst.comp snd) (snd.comp snd))
  refine (list_foldr Primrec.id (const 0) hs).of_eq ?_
  intro l
  change l.foldr (· + ·) 0 = l.sum
  induction l <;> simp_all

private theorem prod_prim : Primrec (fun l : List ℕ => l.prod) := by
  have hs : Primrec₂ (fun _ : List ℕ => fun p : ℕ × ℕ => p.1 * p.2) :=
    Primrec₂.mk (nat_mul.comp (fst.comp snd) (snd.comp snd))
  refine (list_foldr Primrec.id (const 1) hs).of_eq ?_
  intro l
  change l.foldr (· * ·) 1 = l.prod
  induction l <;> simp_all

private theorem atomValue_prim {X : Type} [Primcodable X] (b : Bool)
    {t : X → Table} {y : X → Assignment} {a : X → AtomWord}
    (ht : Primrec t) (hy : Primrec y) (ha : Primrec a) :
    Primrec fun x => atomValue b (t x) (y x) (a x) := by
  have hm : Primrec fun x => (a x).2.map (readTable (y x)) :=
    list_map (snd.comp ha) (Primrec₂.mk (readTable_prim.comp (hy.comp fst) snd))
  exact (limit_prim b).comp (readTable_prim.comp ht ((fst.comp ha).pair hm))

private theorem rowValue_prim {X : Type} [Primcodable X] (b : Bool)
    {t : X → Table} {y : X → Assignment} {q : X → Word}
    (ht : Primrec t) (hq : Primrec q) (hy : Primrec y) :
    Primrec fun x => rowValue b (t x) (q x) (y x) :=
  prod_prim.comp (list_map hq
    (Primrec₂.mk (atomValue_prim b (ht.comp fst) (hy.comp fst) snd)))

theorem valueCode_prim (b : Bool) : Primrec₂ (valueCode b) :=
  Primrec₂.mk (sum_prim.comp
    (list_map (assign_prim.comp (fst.comp fst) (keys_prim.comp snd))
      (Primrec₂.mk (rowValue_prim b (snd.comp (fst.comp fst)) (snd.comp fst) snd))))

theorem witness_re (b : Bool) :
    REPred fun w : Instance => ∃ c : Certificate, valueCode b c w.2 < valueCode b c w.1 := by
  apply re_exists (fun (w : Instance) (c : Certificate) => valueCode b c w.2 < valueCode b c w.1)
  exact (nat_lt.comp ((valueCode_prim b).comp snd (snd.comp fst))
    ((valueCode_prim b).comp snd (fst.comp fst))).primrecRel

end Amplify.CQ.Code
