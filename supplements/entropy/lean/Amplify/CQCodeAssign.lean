import Amplify.CQCodeDecision

/-! Enumerating assignments on a list of distinct variable names gives
exactly the sum over assignments in the finite-domain semantics. -/
namespace Amplify.CQ.Code

variable {D K A : Type} {n : ℕ}

theorem readTable_map [DecidableEq K] [DecidableEq A]
    (l : List A) (k : A → K) (g : A → ℕ) (hi : Function.Injective k) (a : A) :
    readTable (l.map (fun u => (k u,g u))) (k a) = if a ∈ l then g a else 0 := by
  unfold readTable
  induction l with
  | nil => simp
  | cons u l ih =>
    by_cases hu : u = a
    · subst u; simp
    · simp [hu,Ne.symm hu,hi.eq_iff,ih]

abbrev Member (l : List ℕ) := {i // i ∈ l}

def asList (l : List ℕ) (e : D ≃ Fin n) (x : Member l → D) : Assignment :=
  l.attach.map (fun u => (u.val,(e (x u)).val))

theorem read_asList (l : List ℕ) (e : D ≃ Fin n) (x : Member l → D) (u : Member l) :
    readTable (asList l e x) u.val = (e (x u)).val := by
  unfold asList
  rw [readTable_map l.attach Subtype.val (fun i => (e (x i)).val) Subtype.val_injective u,
    if_pos (List.mem_attach _ _)]

def splitAssign (v : ℕ) (l : List ℕ) (hv : v ∉ l) :
    (Member (v::l) → D) ≃ D × (Member l → D) where
  toFun x := (x ⟨v,List.mem_cons_self⟩,fun i => x ⟨i.val,List.mem_cons.mpr (.inr i.property)⟩)
  invFun p i := if h : i.val = v then p.1 else p.2 ⟨i.val,(List.mem_cons.mp i.property).resolve_left h⟩
  left_inv x := by
    funext i
    dsimp
    split
    · congr 1
      exact Subtype.ext (Eq.symm ‹i.val = v›)
    · rfl
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      have hn : i.val ≠ v := fun h => hv (h ▸ i.property)
      simp [hn]

theorem asList_cons (v : ℕ) (l : List ℕ) (hv : v ∉ l) (e : D ≃ Fin n)
    (x : Member (v::l) → D) :
    asList (v::l) e x =
      (v,(e ((splitAssign v l hv x).1)).val)::asList l e (splitAssign v l hv x).2 := by
  simp only [asList,List.attach_cons,List.map_cons,List.map_map]
  rfl

private theorem sum_bind {X Y : Type} (l : List X) (f : X → List Y) (g : Y → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem sum_assign [Fintype D] (e : D ≃ Fin n) (l : List ℕ) (hn : l.Nodup)
    (g : Assignment → ℕ) :
    ((assign n l).map g).sum = ∑ x : Member l → D, g (asList l e x) := by
  induction l generalizing g with
  | nil =>
    letI : IsEmpty (Member []) := ⟨fun i => by have := i.property; simp at this⟩
    rw [Fintype.sum_unique]
    simp [assign,asList]
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp hn
    let φ := (splitAssign v l hv (D := D))
    rw [assign, sum_bind, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range, Finset.sum_range, ← e.sum_comp,
      ← φ.symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.map_map,ih hl]
    apply Finset.sum_congr rfl
    intro x _
    rw [asList_cons v l hv, show splitAssign v l hv (φ.symm (i,x)) = (i,x) from
      φ.apply_symm_apply (i,x)]
    rfl

def keysEquiv (q : Word) : Member (keys q) ≃ vars q where
  toFun i := ⟨i.val, List.mem_toFinset.mpr (List.mem_dedup.mp i.property)⟩
  invFun i := ⟨i.val, List.mem_dedup.mpr (List.mem_toFinset.mp i.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem subst_read (q : Word) (e : D ≃ Fin n) (x : Member (keys q) → D) (l : List ℕ)
    (h : ∀ i ∈ l, i ∈ vars q) :
    l.map (readTable (asList (keys q) e x)) =
      (subst (x ∘ (keysEquiv q).symm) l).map (fun y => (e y).val) := by
  unfold subst
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    have he := read_asList (keys q) e x ((keysEquiv q).symm ⟨i,h.1⟩)
    simp only [List.map_cons,List.filterMap_cons,dif_pos h.1,ih h.2]
    exact congrArg (fun z => z :: _) he

theorem valueCode_eq [Fintype D] (d : Data D) (e : D ≃ Fin n)
    (b : Bool) (t : Table)
    (h : ∀ r l, limit b (readTable t (r, l.map (fun y => (e y).val))) = d.weight r l)
    (q : Word) :
    valueCode b (n,t) q = eval d q := by
  unfold valueCode eval
  rw [sum_assign e (keys q) (List.nodup_dedup _)]
  apply Fintype.sum_equiv (Equiv.arrowCongr (keysEquiv q) (Equiv.refl D))
  intro x
  unfold rowValue term
  congr 1
  apply List.map_congr_left
  intro a ha
  have hm : ∀ i ∈ a.2, i ∈ vars q := fun i hi =>
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha,hi⟩)
  unfold atomValue
  rw [subst_read q e x _ hm, h]
  rfl

end Amplify.CQ.Code
