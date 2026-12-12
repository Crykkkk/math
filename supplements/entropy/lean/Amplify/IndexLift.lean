import Amplify.IndexEntropy
import Amplify.IndexChain
import Mathlib.Data.Fin.Basic

/-! A directed single-unicast graph with one chain per repeatedly demanded
message. Channel vertices are themselves decoded from the original tuple. -/
noncomputable section
namespace Amplify.Index
namespace Lift
open Classical
variable {R W A : Type} {k : ℕ}

abbrev V (R W : Type) (k : ℕ) := R ⊕ W ⊕ (R × Fin k × Bool)
abbrev Demand (R W : Type) (k : ℕ) := R → Fin (k+1) → Finset (R ⊕ W)
def root (r : R) : V R W k := .inl r
def wire (w : W) : V R W k := .inr (.inl w)
def pad (r : R) (i : Fin k) : V R W k := .inr (.inr (r,i,false))
def box (r : R) (i : Fin k) : V R W k := .inr (.inr (r,i,true))
def base : R ⊕ W → V R W k := Sum.elim root wire

variable (D : Demand R W k)

def side (r : R) (i : Fin (k+1)) : Finset (V R W k) := (D r i).image base
def stage (r : R) (i : Fin (k+1)) : Finset (V R W k) :=
  Fin.cases (side D r 0) (fun j => {box r j, pad r j}) i

@[simp] theorem stage_zero (r : R) : stage D r 0 = side D r 0 := by simp [stage]
@[simp] theorem stage_succ (r : R) (i : Fin k) :
    stage D r i.succ = {box r i, pad r i} := by simp [stage]

def graph [Fintype R] : Graph (V R W k)
  | .inl r => stage D r (Fin.last k)
  | .inr (.inl _) => Finset.univ.image root
  | .inr (.inr (r,i,false)) => insert (box r i) (side D r i.succ)
  | .inr (.inr (r,i,true)) => insert (pad r i) (stage D r i.castSucc)

theorem side_no_aux (r : R) (i : Fin (k+1)) (z : R × Fin k × Bool) :
    Sum.inr (.inr z) ∉ side D r i := by
  intro h
  obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
  cases a <;> cases e

theorem loopless [Fintype R] (d : ∀ r i, Sum.inl r ∉ D r i) : Loopless (graph D) := by
  have r0 (r : R) (i : Fin (k+1)) : root r ∉ stage D r i := by
    induction i using Fin.cases with
    | zero =>
      rw [stage_zero]
      intro h
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
      cases a with
      | inl a => cases e; exact d _ _ ha
      | inr a => cases e
    | succ j => simp [root,box,pad]
  have box0 (r : R) (i : Fin k) (j : Fin (k+1)) (le : j.val ≤ i.val) :
      box r i ∉ stage D r j := by
    induction j using Fin.cases with
    | zero => rw [stage_zero]; exact side_no_aux D r _ _
    | succ j =>
      have ne : i ≠ j := by intro e; subst j; simp at le
      simp [box,pad,ne]
  rintro (r | (w | ⟨r,i,_|_⟩))
  · exact r0 _ _
  · simp [graph,root]
  · rw [graph]
    exact fun h => (Finset.mem_insert.mp h).elim (fun e => by cases e)
      (fun e => side_no_aux D r _ _ e)
  · rw [graph]
    exact fun h => (Finset.mem_insert.mp h).elim (fun e => by cases e)
      (box0 r i _ le_rfl)

def flatten (x : R → A) (w : W → A) : R ⊕ W → A := Sum.elim x w

def lift [AddCommGroup A] (f : (R → A) → W → A)
    (a : (R → A) × (R → Fin k → A)) : V R W k → A
  | .inl r => a.1 r
  | .inr (.inl w) => f a.1 w
  | .inr (.inr (r,i,false)) => a.2 r i
  | .inr (.inr (r,i,true)) => a.1 r + a.2 r i

theorem lift_inj [AddCommGroup A] (f : (R → A) → W → A) :
    Function.Injective (lift (k := k) f) := by
  intro a b h
  exact Prod.ext (funext fun r => congrFun h (root r))
    (funext fun r => funext fun i => congrFun h (pad r i))

def GroupFree (S : Finset (R → A)) (f : (R → A) → W → A) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ r i,
    (∀ j ∈ D r i, flatten x (f x) j = flatten y (f y) j) → x r = y r

variable [Fintype R] [AddCommGroup A]
variable {D}
theorem lift_free {S : Finset (R → A)} {f : (R → A) → W → A}
    (s : GroupFree D S f) (P : Finset (R → Fin k → A)) :
    Free (graph D) ((S ×ˢ P).image (lift f)) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  have fromSide (r : R) (i : Fin (k+1))
      (e : ∀ j ∈ side D r i, lift f a j = lift f b j) : a.1 r = b.1 r := by
    apply s (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1 r i
    intro j hj
    have t := e (base j) (Finset.mem_image_of_mem _ hj)
    cases j <;> exact t
  have fromStage (r : R) (i : Fin (k+1))
      (e : ∀ j ∈ stage D r i, lift f a j = lift f b j) : a.1 r = b.1 r := by
    induction i using Fin.cases with
    | zero => rw [stage_zero] at e; exact fromSide _ _ e
    | succ j =>
      have p : a.2 r j = b.2 r j := e (pad r j) (by simp)
      have q : a.1 r + a.2 r j = b.1 r + b.2 r j := e (box r j) (by simp)
      exact add_right_cancel (p ▸ q : a.1 r + b.2 r j = b.1 r + b.2 r j)
  rintro (r | (w | ⟨r,i,_|_⟩)) e
  · exact fromStage _ (Fin.last k) e
  · have ab : a.1 = b.1 := funext fun r =>
      e (root r) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact congrArg (fun x => f x w) ab
  · rw [graph] at e
    have m := fromSide r i.succ (fun j h => e j (Finset.mem_insert_of_mem h))
    have q : a.1 r + a.2 r i = b.1 r + b.2 r i := e (box r i) (by simp)
    rw [m] at q
    exact add_left_cancel q
  · rw [graph] at e
    have m := fromStage r i.castSucc (fun j h => e j (Finset.mem_insert_of_mem h))
    exact congrArg₂ (· + ·) m (show a.2 r i = b.2 r i from e (pad r i) (by simp))

omit [Fintype R] in
theorem lift_card (S : Finset (R → A)) (f : (R → A) → W → A)
    (P : Finset (R → Fin k → A)) :
    ((S ×ˢ P).image (lift f)).card = S.card * P.card :=
  (Finset.card_image_of_injective _ (lift_inj (k := k) f)).trans (Finset.card_product _ _)

theorem lift_saves [Fintype A] [Fintype W] {S : Finset (R → A)}
    {f : (R → A) → W → A} (s : GroupFree D S f) {r : ℕ}
    (large : Fintype.card A ^ r < S.card) :
    Saves (graph D) (r + k * Fintype.card R) := by
  apply saves_of_wins
  refine ⟨A,inferInstance,inferInstance,_,lift_free s Finset.univ,?_⟩
  rw [lift_card,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
    pow_add]
  exact Nat.mul_lt_mul_of_pos_right large (by positivity)

end Lift
end Amplify.Index
