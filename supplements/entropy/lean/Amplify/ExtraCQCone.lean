import Amplify.ExtraCQGap

/-! Adding a fresh variable in the first position of every atom. For each
database the count is the sum of the original counts on the slices. In the
reverse direction every slice can be chosen equal to a given witness. -/
namespace Amplify.CQ.Code
open Classical

def pin (a : AtomWord) : AtomWord := (a.1, 0 :: a.2.map Nat.succ)
def cone (q : Word) : Word := q.map pin
def connect (w : Instance) : Instance := (cone w.1,cone w.2)

def Common (q : Word) : Prop := q ≠ [] ∧ ∃ i : ℕ, ∀ a ∈ q, i ∈ a.2

theorem cone_common {q : Word} (h : q ≠ []) : Common (cone q) := by
  refine ⟨by simpa [cone] using h,0,?_⟩
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact List.mem_cons_self

theorem connect_legal {w : Instance} (h : Legal w) : Legal (connect w) := by
  unfold connect cone Legal
  simp only [← List.map_append]
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  refine ⟨List.cons_ne_nil _ _,?_⟩
  intro b hb e
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
  simp [pin,(h c hc).2 d hd e]

open Primrec in
theorem connect_primrec : Primrec connect := by
  have hp : Primrec pin := Primrec.pair fst (list_cons.comp (const 0)
    (list_map snd (Primrec₂.mk (Primrec.succ.comp snd))))
  have hc : Primrec cone := list_map Primrec.id (Primrec₂.mk (hp.comp snd))
  exact (hc.comp fst).pair (hc.comp snd)

variable {D : Type} {q : Word}

def slice (d : Data D) (x : D) : Data D where
  weight r t := d.weight r (x :: t)
  finite := by
    let f (p : ℕ × List D) := (p.1,x :: p.2)
    have hf : Function.Injective f := by
      rintro ⟨r,t⟩ ⟨s,u⟩ h
      simpa [f] using h
    exact d.finite.preimage hf.injOn

theorem slice_set {d : Data D} (hd : IsSet d) (x : D) : IsSet (slice d x) :=
  fun r l => hd r (x::l)

theorem mem_cone_zero (hq : q ≠ []) : 0 ∈ vars (cone q) := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hq
  rw [vars,List.mem_toFinset,List.mem_flatMap]
  exact ⟨pin a,List.mem_map.mpr ⟨a,ha,rfl⟩,List.mem_cons_self⟩

@[simp] theorem mem_cone_succ (i : ℕ) :
    i.succ ∈ vars (cone q) ↔ i ∈ vars q := by
  simp [vars,cone,pin]

def coneEquiv (D : Type) (hq : q ≠ []) :
    (vars (cone q) → D) ≃ D × (vars q → D) where
  toFun x := (x ⟨0,mem_cone_zero hq⟩,fun i => x ⟨i.val.succ,(mem_cone_succ _).mpr i.property⟩)
  invFun p := fun
    | ⟨0,_⟩ => p.1
    | ⟨i+1,h⟩ => p.2 ⟨i,(mem_cone_succ _).mp h⟩
  left_inv x := by funext j; rcases j with ⟨_|i,h⟩ <;> rfl
  right_inv p := rfl

theorem subst_succ (hq : q ≠ []) (x : vars (cone q) → D) (l : List ℕ) :
    subst x (l.map Nat.succ) = subst (coneEquiv D hq x).2 l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold subst at ih ⊢
    by_cases h : i ∈ vars q
    · simp only [List.map_cons,List.filterMap_cons, dif_pos h,
        dif_pos ((mem_cone_succ i).mpr h), ih]
      rfl
    · simp only [List.map_cons,List.filterMap_cons, dif_neg h,
        dif_neg (mt (mem_cone_succ i).mp h), ih]

theorem term_cone (d : Data D) (hq : q ≠ []) (x : vars (cone q) → D) :
    term d (cone q) x = term (slice d (coneEquiv D hq x).1) q (coneEquiv D hq x).2 := by
  unfold term
  change ((q.map pin).map _).prod = _
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  have he : subst x (pin a).2 =
      (coneEquiv D hq x).1 :: subst (coneEquiv D hq x).2 a.2 := by
    rw [← subst_succ hq x]
    simp only [pin,subst,List.filterMap_cons,dif_pos (mem_cone_zero hq)]
    rfl
  rw [Function.comp_apply,he]
  rfl

variable [Fintype D]

theorem eval_cone (d : Data D) (hq : q ≠ []) :
    eval d (cone q) = ∑ x : D, eval (slice d x) q := by
  unfold eval
  rw [← Fintype.sum_prod_type' (f := fun (x : D) (y : vars q → D) => term (slice d x) q y)]
  exact Fintype.sum_equiv (coneEquiv D hq) _ _ (term_cone d hq)

def stretch (d : Data D) : Data D where
  weight r t := match t with
    | [] => 0
    | _::l => d.weight r l
  finite := by
    let f (p : D × ℕ × List D) := (p.2.1,p.1::p.2.2)
    refine (((Set.finite_univ : (Set.univ : Set D).Finite).prod d.finite).image f).subset ?_
    rintro ⟨r,_|⟨x,l⟩⟩ h
    · exact False.elim (h rfl)
    · exact ⟨(x,r,l),⟨Set.mem_univ _,h⟩,rfl⟩

theorem stretch_set {d : Data D} (hd : IsSet d) : IsSet (stretch d) := by
  intro r l
  cases l with
  | nil => exact Nat.zero_le _
  | cons x l => exact hd r l

theorem eval_stretch (d : Data D) (hq : q ≠ []) :
    eval (stretch d) (cone q) = Fintype.card D * eval d q := by
  rw [eval_cone _ hq]
  have he (x : D) : slice (stretch d) x = d := rfl
  simp [he]

theorem connect_bag {w : Instance} (hl : w.1 ≠ []) (hr : w.2 ≠ []) (h : BagLe w) :
    BagLe (connect w) := by
  intro D _ d
  change eval d (cone w.1) ≤ eval d (cone w.2)
  rw [eval_cone d hl,eval_cone d hr]
  exact Finset.sum_le_sum (fun x _ => h (slice d x))

theorem connect_set {w : Instance} (hl : w.1 ≠ []) (hr : w.2 ≠ []) (h : SetLe w) :
    SetLe (connect w) := by
  intro D _ d hd
  change eval d (cone w.1) ≤ eval d (cone w.2)
  rw [eval_cone d hl,eval_cone d hr]
  exact Finset.sum_le_sum (fun x _ => h (slice d x) (slice_set hd x))

theorem connect_gap {w : Instance} (hl : w.1 ≠ []) (hr : w.2 ≠ []) (h : Gap8 w) :
    Gap8 (connect w) := by
  obtain ⟨D,fin,ne,d,hs,hp,he⟩ := h
  refine ⟨D,fin,ne,stretch d,stretch_set hs,?_⟩
  unfold connect
  dsimp only
  rw [eval_stretch _ hr,eval_stretch _ hl,he,mul_left_comm]
  exact ⟨Nat.mul_pos Fintype.card_pos hp,rfl⟩

end Amplify.CQ.Code
