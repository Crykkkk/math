import Amplify.CQCodeBase

/-! The compiler acts by primitive recursion on natural numbers and lists. -/
namespace Amplify.CQ.Code
open Primrec

private theorem pr_mem {α : Type} [Primcodable α] {i : α → ℕ} {s : α → List ℕ}
    (hi : Primrec i) (hs : Primrec s) : PrimrecPred fun a => i a ∈ s a :=
  (Primrec.nat_lt.comp (Primrec.list_idxOf.comp hi hs) (Primrec.list_length.comp hs)).of_eq
    fun _ => List.idxOf_lt_length_iff

private theorem pr_mask : Primrec₂ mask := by
  let step (a : List ℕ × List ℕ) (p : ℕ × List ℕ) :=
    if p.1 ∈ a.2 then p.1 :: p.2 else p.2
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    exact Primrec.ite (pr_mem (fst.comp snd) (snd.comp fst))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  apply Primrec₂.mk
  refine (Primrec.list_foldr fst (const []) hs).of_eq ?_
  rintro ⟨xs,s⟩
  change xs.foldr (fun i r => if i ∈ s then i :: r else r) [] = mask xs s
  unfold mask
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i ∈ s <;> simp [h,ih]

private theorem pr_aux : Primrec₂ aux := by
  apply Primrec₂.mk
  exact (Primrec.succ.comp (Primrec.encode.comp (pr_mask.comp fst snd))).pair
    (pr_mask.comp fst snd)

private theorem pr_rename {f : ℕ → ℕ} (hf : Primrec f) : Primrec (rename f) := by
  have ht : Primrec fun a : AtomWord => (a.1,a.2.map f) :=
    Primrec.pair fst (Primrec.list_map snd (Primrec₂.mk (hf.comp snd)))
  exact Primrec.list_map Primrec.id (Primrec₂.mk (ht.comp snd))

private theorem pr_times : Primrec₂ times :=
  Primrec₂.mk (list_append.comp ((pr_rename nat_double).comp fst)
    ((pr_rename nat_double_succ).comp snd))

private theorem pr_copies : Primrec₂ copies := by
  have hh : Primrec₂ (fun p : Word => fun r : ℕ × Word => times p r.2) :=
    Primrec₂.mk (pr_times.comp fst (snd.comp snd))
  refine (Primrec.nat_rec (const []) hh).of_eq ?_
  intro p k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (times p) ih

private theorem pr_block : Primrec₂ block :=
  Primrec₂.mk (list_cons.comp ((const 0).pair fst)
    (Primrec.list_map snd (Primrec₂.mk (pr_aux.comp (fst.comp fst) snd))))

private theorem pr_rep {α : Type} [Primcodable α] :
    Primrec₂ (fun a : α => fun k : ℕ => List.replicate k a) := by
  have hs : Primrec₂ (fun a : α => fun r : ℕ × List α => a :: r.2) :=
    Primrec₂.mk (list_cons.comp fst (snd.comp snd))
  refine (Primrec.nat_rec (const []) hs).of_eq ?_
  intro a k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact congrArg (a :: ·) ih

private theorem pr_leaves {α : Type} [Primcodable α] {xs : α → List ℕ}
    {k : α → ℕ} {P : α → List (List ℕ)} (hx : Primrec xs) (hk : Primrec k)
    (hp : Primrec P) : Primrec fun a => leaves (xs a) (k a) (P a) := by
  let step (a : α) (p : List ℕ × Word) :=
    times (List.replicate (k a+1) (aux (xs a) p.1)) p.2
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    exact pr_times.comp (pr_rep.comp (pr_aux.comp (hx.comp fst) (fst.comp snd))
      (Primrec.succ.comp (hk.comp fst))) (snd.comp snd)
  refine (Primrec.list_foldr hp (const []) hs).of_eq ?_
  intro a
  induction P a with
  | nil => rfl
  | cons s l ih =>
    exact congrArg (times (List.replicate (k a+1) (aux (xs a) s))) ih

private theorem pr_rootName : Primrec₂ rootName := by
  have hs : Primrec₂ (fun _ : ℕ => fun r : ℕ × ℕ => evenName r.2) :=
    Primrec₂.mk (nat_double.comp (snd.comp snd))
  refine (Primrec.nat_rec Primrec.id hs).of_eq ?_
  intro i k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg evenName ih

private theorem pr_newRow {α : Type} [Primcodable α] {xs s : α → List ℕ} {k : α → ℕ}
    (hx : Primrec xs) (hs : Primrec s) (hk : Primrec k) :
    Primrec fun a => newRow (xs a) (s a) (k a) := by
  let cmd (a : α) (i : ℕ) :=
    if i ∈ s a then evenName (rootName i (k a)) else oddName i
  have hp : Primrec₂ cmd := by
    apply Primrec₂.mk
    exact Primrec.ite (pr_mem snd (hs.comp fst))
      (nat_double.comp (pr_rootName.comp snd (hk.comp fst))) (nat_double_succ.comp snd)
  exact Primrec.pair (const 0) (Primrec.list_map hx hp)

private theorem pr_star : Primrec₂ star := by
  let step (a : List ℕ × List (List ℕ)) (p : List ℕ × List (List ℕ) × Word) :=
    newRow a.1 p.1 p.2.1.length :: rename evenName p.2.2
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    exact list_cons.comp (pr_newRow (fst.comp fst) (fst.comp snd)
      (list_length.comp (fst.comp (snd.comp snd))))
      ((pr_rename nat_double).comp (snd.comp (snd.comp snd)))
  apply Primrec₂.mk
  refine (Primrec.list_rec snd (list_cons.comp ((const 0).pair fst) (const [])) hs).of_eq ?_
  rintro ⟨xs,N⟩
  change List.recOn (motive := fun _ => Word) N [(0,xs)]
    (fun s l r => newRow xs s l.length :: rename evenName r) = star xs N
  induction N with
  | nil => rfl
  | cons s l ih =>
    exact congrArg (fun r => newRow xs s l.length :: rename evenName r) ih

theorem compile_primrec : Primrec compile :=
  Primrec.pair
    (pr_copies.comp (pr_block.comp fst (fst.comp snd))
      (Primrec.succ.comp (list_length.comp (snd.comp snd))))
    (pr_times.comp (pr_star.comp fst (snd.comp snd))
      (pr_leaves fst (list_length.comp (snd.comp snd)) (fst.comp snd)))

end Amplify.CQ.Code
