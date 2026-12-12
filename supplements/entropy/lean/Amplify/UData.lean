import Amplify.Machine
import Amplify.Correlation

/-! Shared two-site language for the universal construction.
An instruction has one independently labelled source per slot and one
destination per slot. Positive direction is the right stack. -/
noncomputable section
namespace Amplify.U
open Classical Finset

abbrev Column := Col
variable {k l : ℕ}
structure Pattern (k l : ℕ) where
  left : Fin k → Column
  right : Fin l → Column
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  apart : ∀ i j, left i ≠ right j

def consecutive (k l : ℕ) (h : k+l ≤ 3) : Pattern k l where
  left i := ⟨i.val,by omega⟩
  right j := ⟨k+j.val,by omega⟩
  left_inj := fun _ _ h => Fin.ext (congrArg (fun u : Column => u.val) h)
  right_inj := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (fun u : Column => u.val) h))
  apart := by
    intro i j he
    have h' : i.val = k+j.val := congrArg (fun u : Column => u.val) he
    omega

def Pattern.src (p : Pattern k l) (c : Column) (i : Fin k) := c + p.left i
def Pattern.dst (p : Pattern k l) (c : Column) (j : Fin l) := c + p.right j

theorem Pattern.src_inj (p : Pattern k l) (c : Column) : Function.Injective (p.src c) :=
  fun _ _ h => p.left_inj (add_left_cancel h)
theorem Pattern.dst_inj (p : Pattern k l) (c : Column) : Function.Injective (p.dst c) :=
  fun _ _ h => p.right_inj (add_left_cancel h)
theorem Pattern.separate (p : Pattern k l) (c : Column) (i : Fin k) (j : Fin l) :
    p.src c i ≠ p.dst c j := fun h => p.apart i j (add_left_cancel h)


variable {Q A I L : Type}

structure Rule (Q A : Type) where
  k : ℕ
  l : ℕ
  old : Fin k → Q
  new : Fin l → Q
  bound : k+l ≤ 3
  dir : Bool
  pop : Bool
  push : Bool
  top : Bool → Option A
  write : A
  orientPop : push = false → dir = true
  orientPush : pop = false → push = true → dir = false

structure Table (Q A I : Type) where
  entry : Q
  rule : I → Rule Q A

namespace Rule
variable (r : Rule Q A)
def pat := consecutive r.k r.l r.bound
def both := r.pop && r.push
def moving := r.pop || r.push
def active (i : Bool) : Prop := r.both = true ∨ i = true
def popTop := r.top r.dir
def keepTop := r.top (!r.dir)
def meets (i : Fin r.k) (v : Config Q A) : Prop :=
  v.q = r.old i ∧ ∀ s, r.active s → (v.stack s).head? = r.top s
def reaches (v w : Config Q A) (j : Fin r.l) : Prop :=
  w.q = r.new j ∧
  (r.pop = true → w.stack r.dir = (v.stack r.dir).tail) ∧
  (r.push = true → w.stack (!r.dir) = r.write :: v.stack (!r.dir)) ∧
  (r.moving = false → w.stack true = v.stack true)

theorem active_pop (hp : r.pop = true) : r.active r.dir := by
  cases h : r.push
  · exact Or.inr (r.orientPop h)
  · exact Or.inl (by simp [both,h,hp])
theorem active_push (hp : r.push = true) : r.active (!r.dir) := by
  cases h : r.pop
  · exact Or.inr (by simp [r.orientPush h hp])
  · exact Or.inl (by simp [both,h,hp])
end Rule

structure Routes (T : Table Q A I) where
  V : Type
  [fin : Fintype V]
  loc : V → Config Q A
  entry : ∀ v, (loc v).q = T.entry → (loc v).stack false = []
  assign : ∀ i, {p : Fin (T.rule i).k × V // (T.rule i).meets p.1 (loc p.2)} ↪
    Fin (T.rule i).l × V
  step : ∀ i p, (T.rule i).reaches (loc p.val.2) (loc (assign i p).2) (assign i p).1

attribute [instance] Routes.fin
variable {T : Table Q A I}

def Routes.count (R : Routes T) (q : Q) :=
  Fintype.card {v : R.V // (R.loc v).q = q ∧ (R.loc v).stack true = []}

abbrev Port (T : Table Q A I) := (i : I) × Column × Fin (T.rule i).l
def port (T : Table Q A I) (i : I) (c : Column) (j : Fin (T.rule i).l) : Port T := ⟨i,c,j⟩

inductive SiteKey (T : Table Q A I) where
  | x (c : Column)
  | state (c : Column) (q : Q)
  | digit (c : Column) (i : Bool) (d : Option A)
  | aux (c : Column) (i : Bool)
  | w (p : Port T)
  | p (u : Port T) (i : Bool)
  | t (u : Port T)
  deriving Fintype

inductive EdgeKey (T : Table Q A I) where
  | d (c : Column) (i : Bool)
  | t (u : Port T)
  deriving Fintype

abbrev Key (T : Table Q A I) := Bool × (SiteKey T ⊕ EdgeKey T)
abbrev Values (T : Table Q A I) (L : Type) := Key T → L
abbrev Site (T : Table Q A I) (L : Type) := SiteKey T → L
abbrev Edge (T : Table Q A I) (L : Type) := EdgeKey T → L
def site (v : Values T L) (z : Bool) : Site T L := fun i => v (z,.inl i)
def edge (v : Values T L) (z : Bool) : Edge T L := fun i => v (z,.inr i)

structure Cost (L : Type) where
  fd : L → L → Prop
  mi : L → L → Prop
  tc : (Column → L) → Prop

variable [SemilatticeSup L] [OrderBot L]
def bound (H : L → ℝ) (δ : ℝ) : Cost L :=
  ⟨fun x y => condH H x y ≤ δ, fun x y => mi H x y ≤ δ, fun f => tc H univ f ≤ δ⟩
def frames (u : Site T L) := univ.sup (fun c => u (.x c))
def src (u : Site T L) (i : I) (c : Column) :=
  univ.sup (fun a => u (.x ((T.rule i).pat.src c a)))
def dst (u : Site T L) (i : I) (c : Column) :=
  univ.sup (fun j => u (.x ((T.rule i).pat.dst c j)))
def guard (u : Site T L) (i : I) (c : Column) :=
  let r := T.rule i
  univ.sup fun a => let s := r.pat.src c a
    u (.state s (r.old a)) ⊔ u (.digit s true (r.top true)) ⊔
      if r.both then u (.digit s false (r.top false)) else ⊥
def center (u : Site T L) (e : Edge T L) (i : I) (c : Column) :=
  univ.sup fun j => e (.t (port T i c j)) ⊔ if (T.rule i).push then u (.w (port T i c j)) else ⊥
def route (e : Edge T L) (i : I) (c : Column) :=
  univ.sup fun j => e (.t (port T i c j))
def stay (u : Site T L) (i : I) (c : Column) :=
  univ.sup fun j => u (.t (port T i c j))
def srcD (e : Edge T L) (i : I) (c : Column) (s : Bool) :=
  univ.sup fun b => e (.d ((T.rule i).pat.src c b) s)
def srcL (u : Site T L) (i : I) (c : Column) (s : Bool) :=
  univ.sup fun b => u (.aux ((T.rule i).pat.src c b) s)
def srcR (u : Site T L) (i : I) (c : Column) (s : Bool) (d : Option A) :=
  univ.sup fun b => u (.digit ((T.rule i).pat.src c b) s d)
def masks (u : Site T L) (i : I) (c : Column) (s : Bool) :=
  univ.sup fun j => u (.p (port T i c j) s)

end Amplify.U
