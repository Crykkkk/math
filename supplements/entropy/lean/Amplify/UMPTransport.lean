import Amplify.UMPFinite
import Amplify.UFlow

/-! Inject each guarded source fiber into its lawful destinations together with a finite set of discarded scalar slots. The output remembers the full shifted stacks. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}

structure PartialFlow (T : Table Q A I) where
  weight : Q → Stacks A → ℕ
  finite : {st | ∃ q, weight q st ≠ 0}.Finite
  fresh : ∀ st, weight T.entry st ≠ 0 → st false = []
  error : I → Stacks A → ℕ
  balance : ∀ i st, let r := T.rule i
    r.Matches st → (∑ a, weight (r.old a) st) ≤
      (∑ j, weight (r.new j) (r.shift st)) + error i st

namespace PartialFlow
variable (f : PartialFlow T)

def support := f.finite.toFinset
@[simp] theorem mem_support {st : Stacks A} : st ∈ f.support ↔ ∃ q, f.weight q st ≠ 0 :=
  Set.Finite.mem_toFinset _

abbrev V := (st : Stacks A) × (q : Q) × Fin (f.weight q st)
def loc (v : f.V) : Config Q A := ⟨v.2.1,v.1⟩
abbrev Values := (st : ↥f.support) × (q : Q) × Fin (f.weight q st.val)
abbrev Err (i : I) := (st : ↥f.support) × Fin (f.error i st.val)

def values_equiv : f.Values ≃ f.V where
  toFun v := ⟨v.1.val,v.2⟩
  invFun v := ⟨⟨v.1,f.mem_support.mpr ⟨v.2.1,Nat.ne_of_gt (Fin.pos v.2.2)⟩⟩,v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev fiber {n : ℕ} (p : Fin n → Q) (st : Stacks A) := (a : Fin n) × Fin (f.weight (p a) st)

def matchSlots (i : I) (st : Stacks A) (h : (T.rule i).Matches st) :
    f.fiber (T.rule i).old st ↪
      (f.fiber (T.rule i).new ((T.rule i).shift st) ⊕ Fin (f.error i st)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [fiber,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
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

abbrev Domain (i : I) := {p : Fin (T.rule i).k × f.V // (T.rule i).meets p.1 (f.loc p.2)}
abbrev Targets (i : I) := Fin (T.rule i).l × f.V

def desc (i : I) (s : ↥f.support) :
    (f.fiber (T.rule i).new ((T.rule i).shift s.val) ⊕ Fin (f.error i s.val)) →
      (f.Targets i ⊕ f.Err i) :=
  Sum.map (f.onSlot (T.rule i).new ((T.rule i).shift s.val)) (fun v => ⟨s,v⟩)

theorem desc_inj (i : I) (s : ↥f.support) : Function.Injective (f.desc i s) := by
  rintro (x | x) (y | y) h
  · exact congrArg Sum.inl (f.onSlot_inj _ _ (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)

def stackTag (i : I) : (f.Targets i ⊕ f.Err i) → Stacks A :=
  Sum.elim (fun y => y.2.1) (fun e => (T.rule i).shift e.1.val)

theorem desc_stack (i : I) (s : ↥f.support) (x) :
    f.stackTag i (f.desc i s x) = (T.rule i).shift s.val := by
  cases x <;> rfl

theorem desc_reaches (i : I) (s : ↥f.support) (x) {y : f.Targets i}
    (e : f.desc i s x = .inl y) (m : (T.rule i).Matches s.val) (a : Q) :
    (T.rule i).reaches ⟨a,s.val⟩ (f.loc y.2) y.1 := by
  cases x with
  | inr x => cases e
  | inl x =>
    have he : f.onSlot (T.rule i).new ((T.rule i).shift s.val) x = y := Sum.inl.inj e
    subst y
    exact ⟨rfl,((T.rule i).shift_ok s.val m).2⟩

theorem transport (i : I) :
    ∃ e : f.Domain i ↪ (f.Targets i ⊕ f.Err i), ∀ p y, e p = .inl y →
      (T.rule i).reaches (f.loc p.val.2) (f.loc y.2) y.1 := by
  let r := T.rule i
  let S := {st : ↥f.support // r.Matches st.val}
  let D := (s : S) × f.fiber r.old s.val.val
  let u : D → Fin r.k × f.V := fun v => f.onSlot r.old v.1.val.val v.2
  let w : D → (f.Targets i ⊕ f.Err i) := fun v =>
    f.desc i v.1.val (f.matchSlots i v.1.val.val v.1.property v.2)
  have exists_pre (p : f.Domain i) : ∃ v, u v = p.val := by
    rcases p with ⟨⟨a,st,q,t⟩,hq,hm⟩
    change q = r.old a at hq
    subst q
    have hs := f.mem_support.mpr ⟨r.old a,Nat.ne_of_gt (Fin.pos t)⟩
    exact ⟨⟨⟨⟨st,hs⟩,hm⟩,a,t⟩,rfl⟩
  choose g hg using exists_pre
  have inj : Function.Injective w := by
    rintro ⟨⟨s,hs⟩,x⟩ ⟨⟨t,ht⟩,y⟩ e
    have eq := congrArg (f.stackTag i) e
    simp only [w,desc_stack] at eq
    have he : s = t := Subtype.ext (r.shift_inj hs ht eq)
    subst t
    have hz := (f.matchSlots i s.val hs).injective (f.desc_inj i s e)
    exact congrArg _ hz
  refine ⟨⟨w ∘ g,fun a b he => Subtype.ext ((hg a).symm.trans
    ((congrArg u (inj he)).trans (hg b)))⟩,?_⟩
  intro p y he
  rw [show f.loc p.val.2 = f.loc (u (g p)).2 by rw [hg]]
  exact f.desc_reaches i (g p).1.val _ he (g p).1.property _

end PartialFlow

end Amplify.U

