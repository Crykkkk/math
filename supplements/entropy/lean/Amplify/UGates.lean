import Amplify.UFlow
import Amplify.UTree
import Amplify.FixedUnary

/-! Primitive instructions shared by both sides of the tree compiler.
We implement an equality by the two orientations. In particular an
addition uses two *different* controls on its long side. -/
noncomputable section
namespace Amplify.U
open Finset Classical
namespace Gate

variable {S A Q : Type}
def one (x : S) : Fin 1 → S := fun _ => x
def two (x y : S) : Fin 2 → S := fun i => if i = 0 then x else y

def stationary (a : A) (d : Option A) {k l : ℕ} (p : Fin k → S) (t : Fin l → S)
    (h : k+l ≤ 3) : Rule S A :=
  ⟨k,l,p,t,h,true,false,false,(fun _ => d),a,fun _ => rfl,by simp⟩

def plus (a : A) (d : Option A) (x y z : S) (back : Bool) : Rule S A :=
  if back then stationary a d (one z) (two x y) (by decide)
  else stationary a d (two x y) (one z) (by decide)
def same (a : A) (d : Option A) (x y : S) (back : Bool) : Rule S A :=
  if back then stationary a d (one y) (one x) (by decide)
  else stationary a d (one x) (one y) (by decide)
def push (b : A) (d : Option A) (x y : S) : Rule S A :=
  ⟨1,1,one x,one y,by decide,false,false,true,(fun _ => d),b,by simp,fun _ _ => rfl⟩
def pop (b : A) (x y : S) : Rule S A :=
  ⟨1,1,one y,one x,by decide,true,true,false,(fun _ => some b),b,fun _ => rfl,by simp⟩
def machine (f : Q → S) (g : Guard Q A) (a : Act Q A) : Rule S A :=
  ⟨2,1,two (f g.1) (f g.1),one (f a.q),by decide,a.s,true,true,g.2,a.b,by simp,by simp⟩

def Paid (w : S → Stacks A → ℕ) (r : Rule S A) :=
  ∀ st, r.Matches st → (∑ i, w (r.old i) st) ≤ ∑ j, w (r.new j) (r.shift st)

theorem pay_plus (a : A) (d : Option A) {x y z : S} (back : Bool)
    {w : S → Stacks A → ℕ} (h : ∀ st, w x st + w y st = w z st) :
    Paid w (plus a d x y z back) := by
  intro st _
  cases back <;> simp [plus,stationary,one,two,Fin.sum_univ_two,h] <;> exact le_rfl

theorem pay_same (a : A) (d : Option A) {x y : S} (back : Bool)
    {w : S → Stacks A → ℕ} (h : ∀ st, w x st = w y st) :
    Paid w (same a d x y back) := by
  intro st _
  cases back <;> simp [same,stationary,one,h] <;> exact le_rfl

def cons (b : A) (st : Stacks A) : Stacks A := fun i => if i then b :: st true else st false
def cut (st : Stacks A) : Stacks A := fun i => if i then (st true).tail else st false

theorem push_shift (b : A) (d : Option A) (x y : S) (st : Stacks A) :
    (push b d x y).shift st = cons b st := by
  funext s; cases s <;> rfl
theorem pop_shift (b : A) (x y : S) (st : Stacks A) :
    (pop b x y).shift st = cut st := by
  funext s; cases s <;> rfl
theorem cons_cut {b : A} {st : Stacks A} (h : (st true).head? = some b) :
    cons b (cut st) = st := by
  funext s
  cases s
  · rfl
  · change b :: (st true).tail = st true
    cases he : st true <;> simp_all

theorem pay_push (b : A) (d : Option A) {x y : S} {w : S → Stacks A → ℕ}
    (h : ∀ st, w x st = w y (cons b st)) :
    Paid w (push b d x y) := by
  intro st _
  rw [push_shift]
  simp [push,one,h]

theorem pay_pop (b : A) {x y : S} {w : S → Stacks A → ℕ}
    (h : ∀ st, w x st = w y (cons b st)) :
    Paid w (pop b x y) := by
  intro st hm
  have he : (st true).head? = some b := hm true (Or.inr rfl)
  rw [pop_shift]
  simp [pop,one,h,cons_cut he]

theorem machine_shift (f : Q → S) (g : Guard Q A) (a : Act Q A) (st : Stacks A) :
    (machine f g a).shift st = (Config.move ⟨g.1,st⟩ a).stack := by
  funext s
  cases s <;> cases hs : a.s <;> simp [machine,Rule.shift,Config.move,hs]

theorem pay_machine (f : Q → S) (g : Guard Q A) (a : Act Q A)
    {w : S → Stacks A → ℕ}
    (h : ∀ c : Config Q A, c.guard = g →
      2 * w (f c.q) c.stack ≤ w (f a.q) (c.move a).stack) :
    Paid w (machine f g a) := by
  intro st hm
  have he : (Config.mk g.1 st).guard = g :=
    Prod.ext rfl (funext fun i => hm i (Or.inl rfl))
  rw [machine_shift]
  simpa [machine,one,two,Fin.sum_univ_two,two_mul] using h _ he

end Gate
end Amplify.U
