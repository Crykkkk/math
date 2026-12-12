import Amplify.UTrace

/-! Routing lemma. Group by the complete stacks, *not* by their tops.
The map on stacks is injective at a fixed guard. Source and target slots
have independent labels even when some of their controls coincide. -/
noncomputable section
namespace Amplify.U
open Finset Classical
variable {Q A I : Type} {T : Table Q A I}
namespace Rule
variable (r : Rule Q A)

def Matches (st : Stacks A) := ∀ s, r.active s → (st s).head? = r.top s

def shift (st : Stacks A) : Stacks A := fun s =>
  if r.pop = true ∧ s = r.dir then (st s).tail
  else if r.push = true ∧ s = (!r.dir) then r.write :: st s else st s

theorem shift_ok (st : Stacks A) (h : r.Matches st) : r.Updates st (r.shift st) := by
  refine ⟨h, fun hp => by simp [shift,hp], fun hp => by cases he : r.dir <;> simp [shift,hp,he], ?_⟩
  intro s
  simp [moving] at s
  simp [shift,s.1,s.2]

theorem shift_inj {x y : Stacks A} (hx : r.Matches x) (hy : r.Matches y)
    (eq : r.shift x = r.shift y) : x = y := by
  funext s
  have e := congrFun eq s
  unfold shift at e
  split at e
  · rename_i hs
    have a : r.active s := hs.2.symm ▸ r.active_pop hs.1
    have h := (hx s a).trans (hy s a).symm
    have recover {u v : List A} (head : u.head? = v.head?) (tail : u.tail = v.tail) : u = v := by
      cases u <;> cases v <;> simp_all only [List.head?_nil, List.head?_cons,
        List.tail_nil,List.tail_cons,Option.some.injEq,reduceCtorEq]
    exact recover h e
  · split at e
    · exact (List.cons.inj e).2
    · exact e

end Rule

structure Flow (T : Table Q A I) where
  weight : Q → Stacks A → ℕ
  finite : {st | ∃ q, weight q st ≠ 0}.Finite
  fresh : ∀ st, weight T.entry st ≠ 0 → st false = []
  balance : ∀ i st, let r := T.rule i
    r.Matches st → (∑ a, weight (r.old a) st) ≤ ∑ j, weight (r.new j) (r.shift st)

namespace Flow
variable (f : Flow T)
abbrev V := (st : Stacks A) × (q : Q) × Fin (f.weight q st)
def loc (v : f.V) : Config Q A := ⟨v.2.1,v.1⟩
theorem nz (v : f.V) : f.weight v.2.1 v.1 ≠ 0 := Nat.ne_of_gt (Fin.pos v.2.2)

theorem finiteV [Fintype Q] : Finite f.V := by
  let S := {st | ∃ q, f.weight q st ≠ 0}
  letI : Fintype S := f.finite.fintype
  let W := (st : S) × (q : Q) × Fin (f.weight q st.val)
  let g : f.V → W := fun v => ⟨⟨v.1,v.2.1,f.nz v⟩,v.2⟩
  let h : W → f.V := fun v => ⟨v.1.val,v.2⟩
  exact Finite.of_injective g (Function.LeftInverse.injective (g:=h) (by intro v; rfl))

abbrev fiber {n : ℕ} (p : Fin n → Q) (st : Stacks A) := (a : Fin n) × Fin (f.weight (p a) st)
def matchSlots (i : I) (st : Stacks A) (h : (T.rule i).Matches st) :
    f.fiber (T.rule i).old st ↪ f.fiber (T.rule i).new ((T.rule i).shift st) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [fiber,Fintype.card_sigma,Fintype.card_fin]
    exact f.balance i st h))

def onSlot {n : ℕ} (p : Fin n → Q) (st : Stacks A) (x : f.fiber p st) : Fin n × f.V :=
  ⟨x.1,st,p x.1,x.2⟩

theorem onSlot_inj {n : ℕ} (p : Fin n → Q) (st : Stacks A) :
    Function.Injective (f.onSlot p st) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have he : a = b := congrArg Prod.fst h
  subst b
  have hx := Sigma.mk.inj (congrArg Prod.snd h)
  have hx' : (⟨p a,x⟩ : (q : Q) × Fin (f.weight q st)) = ⟨p a,y⟩ := eq_of_heq hx.2
  exact congrArg _ (show x = y from eq_of_heq (Sigma.mk.inj hx').2)

theorem routed (i : I) :
    ∃ e : {p : Fin (T.rule i).k × f.V // (T.rule i).meets p.1 (f.loc p.2)}
      ↪ Fin (T.rule i).l × f.V, ∀ p,
        (T.rule i).reaches (f.loc p.val.2) (f.loc (e p).2) (e p).1 := by
  let r := T.rule i
  let S := {st // r.Matches st}
  let D := (s : S) × f.fiber r.old s.val
  let u : D → Fin r.k × f.V := fun v => f.onSlot r.old v.1.val v.2
  let w : D → Fin r.l × f.V := fun v =>
    f.onSlot r.new (r.shift v.1.val) (f.matchSlots i v.1.val v.1.property v.2)
  have exists_pre (p : {p : Fin r.k × f.V // r.meets p.1 (f.loc p.2)}) : ∃ v, u v = p.val := by
    rcases p with ⟨⟨a,st,q,t⟩,hq,hm⟩
    change q = r.old a at hq
    subst q
    exact ⟨⟨⟨st,hm⟩,a,t⟩,rfl⟩
  choose g hg using exists_pre
  have inj : Function.Injective w := by
    rintro ⟨⟨s,hs⟩,x⟩ ⟨⟨t,ht⟩,y⟩ e
    have eq : r.shift s = r.shift t := congrArg Sigma.fst (congrArg Prod.snd e)
    have he : s = t := r.shift_inj hs ht eq
    subst t
    have hz := (f.matchSlots i s hs).injective (f.onSlot_inj r.new _ e)
    exact congrArg _ hz
  refine ⟨⟨w ∘ g,fun a b he => Subtype.ext ((hg a).symm.trans
    ((congrArg u (inj he)).trans (hg b)))⟩,?_⟩
  intro p
  change r.reaches (f.loc p.val.2) (f.loc (w (g p)).2) (w (g p)).1
  rw [show f.loc p.val.2 = f.loc (u (g p)).2 by rw [hg]]
  exact ⟨rfl,(r.shift_ok (g p).1.val (g p).1.property).2⟩

variable [Fintype Q]
def routes : Routes T :=
  letI : Finite f.V := f.finiteV
  letI : Fintype f.V := Fintype.ofFinite _
  { V := f.V
    loc := f.loc
    entry := by
      rintro ⟨st,q,t⟩ h
      change q = T.entry at h
      subst q
      exact f.fresh st (Nat.ne_of_gt (Fin.pos t))
    assign := fun i => (f.routed i).choose
    step := fun i => (f.routed i).choose_spec }

theorem count (q : Q) (emptyLeft : ∀ st, f.weight q st ≠ 0 → st false = []) :
    f.routes.count q = f.weight q (fun _ => []) := by
  let W := {v : f.routes.V // (f.routes.loc v).q = q ∧ (f.routes.loc v).stack true = []}
  let a : Fin (f.weight q (fun _ => [])) → W := fun i => ⟨⟨fun _ => [],q,i⟩,rfl,rfl⟩
  have eq : Function.Bijective a := by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      change (⟨fun _ => [],q,i⟩ : f.V) = ⟨fun _ => [],q,j⟩ at h'
      have e : (⟨q,i⟩ : (s : Q) × Fin (f.weight s (fun _ => []))) = ⟨q,j⟩ :=
        eq_of_heq (Sigma.mk.inj h').2
      exact eq_of_heq (Sigma.mk.inj e).2
    · rintro ⟨⟨st,u,i⟩,hu,ht⟩
      change u = q at hu
      change st true = [] at ht
      subst u
      have e : st = fun _ => [] := funext fun b => by
        cases b
        · exact emptyLeft _ (Nat.ne_of_gt (Fin.pos i))
        · exact ht
      subst st
      exact ⟨i,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective a eq)).symm.trans (Fintype.card_fin _)

end Flow
end Amplify.U
