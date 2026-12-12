import Amplify.FixedRectWindow

/-! Concrete evidence lists for a rectangular instruction. Depth 0 is the
top, depth n is the bottom readout. The n directed outgoing edges are at
depths 0 through n-1. The incoming auxiliary at depth i+1 is read from
edge i. A one-sided rule omits the entire retained stack. -/
noncomputable section
namespace Amplify.Fixed.Rect
open Finset
variable {L : Type} [SemilatticeSup L] [OrderBot L] {H : L → ℝ} {δ : ℝ}
    {n m k l p q : ℕ} {x y w : L}

namespace Reads

theorem weaken (h : Reads H δ n x w) (hn : n ≤ m) : Reads H δ m x w := by
  obtain ⟨J,f,a,b,t,e,r⟩ := h
  exact ⟨J,f,a,b,t.trans hn,e,r⟩

theorem joined (a : Reads H δ n x w) (b : Reads H δ m y w) :
    Reads H δ (n+m) (x ⊔ y) w := by
  obtain ⟨I,fi,pi,ci,hi,xi,ri⟩ := a
  obtain ⟨J,fj,pj,cj,hj,xj,rj⟩ := b
  let u := Sum.elim pi pj
  refine ⟨I ⊕ J,inferInstance,u,Sum.elim ci cj,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hi hj
  · refine sup_le (xi.trans ?_) (xj.trans ?_)
    · exact Finset.sup_le fun i _ => le_sup (f:=u) (mem_univ (Sum.inl i))
    · exact Finset.sup_le fun j _ => le_sup (f:=u) (mem_univ (Sum.inr j))
  · rintro (i|j)
    · exact ri i
    · exact rj j

theorem family {I : Type} {s : Finset I} {f : I → L}
    (h : ∀ i ∈ s, Reads H δ n (f i) w) : Reads H δ (s.card*n) (s.sup f) w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Reads.none (by simp)
  | @insert i s hi ih =>
    rw [sup_insert,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (h i (mem_insert_self _ _)).joined (ih fun j hj => h j (mem_insert_of_mem hj))

theorem ranged {f : ℕ → L} (h : ∀ i < n, Reads H δ 1 (f i) w) :
    Reads H δ n ((range n).sup f) w := by
  simpa only [card_range,mul_one] using (family (s:=range n) (f:=f)
    (fun i hi => h i (mem_range.mp hi)))

theorem columns {f : Fin k → L} (h : ∀ i, Reads H δ n (f i) w) :
    Reads H δ (k*n) (univ.sup f) w := by
  simpa only [card_univ,Fintype.card_fin] using (family (s:=univ) (f:=f) (fun i _ => h i))

theorem singletons {f : Fin k → L} (h : ∀ i, Reads H δ 1 (f i) w) :
    Reads H δ k (univ.sup f) w := by simpa only [mul_one] using columns h

end Reads

structure Stack (L : Type) where
  digit : ℕ → L
  edge : ℕ → L
  incoming : ℕ → L

namespace Stack
variable (a : Stack L)
def evidence (n : ℕ) := (range (n+1)).sup a.digit ⊔ (range n).sup a.edge
def extra (n : ℕ) := (range n).sup (fun t => a.incoming (t+1))

theorem digit_le {t : ℕ} (h : t ≤ n) : a.digit t ≤ a.evidence n :=
  (le_sup (f:=a.digit) (mem_range.mpr (Nat.lt_succ_of_le h))).trans le_sup_left

theorem edge_le {t : ℕ} (h : t < n) : a.edge t ≤ a.evidence n :=
  (le_sup (f:=a.edge) (mem_range.mpr h)).trans le_sup_right

theorem incoming_le {t : ℕ} (h : t < n) : a.incoming (t+1) ≤ a.extra n :=
  le_sup (f:=fun i => a.incoming (i+1)) (mem_range.mpr h)

theorem reads (d : ∀ i ≤ n, Reads H δ 1 (a.digit i) w)
    (e : ∀ i < n, Reads H δ 1 (a.edge i) w) :
    Reads H δ (2*n+1) (a.evidence n) w := by
  have hd := Reads.ranged (n:=n+1) (f:=a.digit) (fun i hi => d i (Nat.le_of_lt_succ hi))
  exact (hd.joined (Reads.ranged e)).weaken (by omega)

theorem extras (h : a.evidence n ≤ w)
    (b : ∀ i < n, condH H (a.incoming (i+1)) (a.edge i) ≤ δ) :
    Reads H δ n (a.extra n) w :=
  Reads.ranged (fun i hi => Reads.one ((a.edge_le hi).trans h) (b i hi))

/-- Local background terms at the actual depths of a stack. -/
theorem from_frames (frames : ℕ → L) (mem : ∀ t ≤ n, frames t ≤ w)
    (d : ∀ i ≤ n, condH H (a.digit i) (frames i) ≤ δ)
    (e : ∀ i < n, condH H (a.edge i) (frames i ⊔ frames (i+1)) ≤ δ) :
    Reads H δ (2*n+1) (a.evidence n) w :=
  a.reads (fun _ hi => .one (mem _ hi) (d _ hi))
    (fun _ hi => .one (sup_le (mem _ hi.le) (mem _ hi)) (e _ hi))
end Stack

structure Evidence (L : Type) where
  state : L
  pop : Stack L
  keep : Stack L

namespace Evidence
variable (a : Evidence L) (both : Bool)

def obs (p q : ℕ) := a.state ⊔ a.pop.evidence p ⊔ if both then a.keep.evidence q else ⊥

theorem pop_le : a.pop.evidence p ≤ a.obs both p q := le_sup_right.trans le_sup_left
theorem keep_le (h : both = true) : a.keep.evidence q ≤ a.obs both p q := by
  subst both
  exact le_sup_right

theorem reads (len : p+q+1 ≤ m)
    (hs : Reads H δ 1 a.state w)
    (hp : Reads H δ (2*p+1) (a.pop.evidence p) w)
    (hk : both = true → Reads H δ (2*q+1) (a.keep.evidence q) w) :
    Reads H δ (3*m) (a.obs both p q) w := by
  have hu : Reads H δ (2*q+1) (if both then a.keep.evidence q else ⊥) w := by
    split
    · exact hk ‹_›
    · exact Reads.none rfl
  exact ((hs.joined hp).joined hu).weaken (by omega)

end Evidence

/-- All arrays refer to a single placement. Source readouts and incoming
auxiliaries use source slots. Central masks and tail masks use destination
slots. A side mask at argument d is located at old depth d. -/
structure Instruction (L : Type) (k l : ℕ) where
  both : Bool
  p : ℕ
  q : ℕ
  old : Fin k → Evidence L
  next : Fin l → Evidence L
  guard : L
  T : Fin l → L
  W : Fin l → L
  P : Fin l → ℕ → L
  Q : Fin l → ℕ → L

namespace Instruction
variable (a : Instruction L k l)

def source (i : Fin k) := (a.old i).obs a.both a.p a.q
def target (j : Fin l) := (a.next j).obs a.both (a.p-1) (a.q+1)
def auxiliary := univ.sup (fun i => (a.old i).pop.extra a.p ⊔
  if a.both then (a.old i).keep.extra a.q else ⊥)
def exposed := univ.sup (fun j => if 0 < a.p then a.P j 1 else ⊥)
def known (w : L) := a.exposed ⊔ (a.auxiliary ⊔ w)

def pdig (d : ℕ) := univ.sup (fun i => (a.old i).pop.digit d)
def pedge (d : ℕ) := univ.sup (fun i => (a.old i).pop.edge d)
def pinc (d : ℕ) := univ.sup (fun i => (a.old i).pop.incoming d)
def qdig (d : ℕ) := univ.sup (fun i => (a.old i).keep.digit d)
def qedge (d : ℕ) := univ.sup (fun i => (a.old i).keep.edge d)
def qinc (d : ℕ) := univ.sup (fun i => (a.old i).keep.incoming d)

/-- Slot-specific local recoveries at old positive depths. The target
readout is at old depth d+1 translated by -1 or +1. -/
structure Rules (H : L → ℝ) (δ : ℝ) : Prop where
  pop_bridge : ∀ i d, d < a.p →
    condH H ((a.old i).pop.incoming (d+1)) ((a.old i).pop.edge d) ≤ δ
  keep_bridge : a.both = true → ∀ i d, d < a.q →
    condH H ((a.old i).keep.incoming (d+1)) ((a.old i).keep.edge d) ≤ δ
  state : ∀ j, condH H (a.next j).state (a.guard ⊔ a.T j) ≤ δ
  empty : a.p = 0 → ∀ j, condH H ((a.next j).pop.digit 0) (a.guard ⊔ a.T j) ≤ δ
  reveal : 0 < a.p → ∀ j, condH H (a.P j 1) (a.guard ⊔ a.T j ⊔ a.pedge 0) ≤ δ
  pop_digit : ∀ j d, d < a.p →
    condH H ((a.next j).pop.digit d) (a.P j (d+1) ⊔ a.pinc (d+1) ⊔ a.pdig (d+1)) ≤ δ
  pop_edge : ∀ j d, d+1 < a.p →
    condH H ((a.next j).pop.edge d)
      (a.P j (d+1) ⊔ a.P j (d+2) ⊔ a.pinc (d+1) ⊔ a.pedge (d+1)) ≤ δ
  first : a.both = true → ∀ j,
    condH H ((a.next j).keep.digit 0) (a.guard ⊔ a.T j) ≤ δ
  first_edge : a.both = true → ∀ j,
    condH H ((a.next j).keep.edge 0) (a.T j ⊔ a.W j) ≤ δ
  old_top : a.both = true → ∀ j,
    condH H ((a.next j).keep.digit 1) (a.guard ⊔ a.W j) ≤ δ
  old_edge : a.both = true → 0 < a.q → ∀ j,
    condH H ((a.next j).keep.edge 1)
      (a.guard ⊔ a.W j ⊔ a.Q j 1 ⊔ a.qedge 0) ≤ δ
  keep_digit : a.both = true → ∀ j d, d < a.q →
    condH H ((a.next j).keep.digit (d+2))
      (a.Q j (d+1) ⊔ a.qinc (d+1) ⊔ a.qdig (d+1)) ≤ δ
  keep_edge : a.both = true → ∀ j d, d+1 < a.q →
    condH H ((a.next j).keep.edge (d+2))
      (a.Q j (d+1) ⊔ a.Q j (d+2) ⊔ a.qinc (d+1) ⊔ a.qedge (d+1)) ≤ δ
structure Local (H : L → ℝ) (δ : ℝ) (m : ℕ) (w : L) : Prop extends a.Rules H δ where
  length : a.p + a.q + 1 ≤ m
  newLength : a.both = true → (a.p-1) + (a.q+1) + 1 ≤ m
  old : ∀ i, a.source i ≤ w
  guard : a.guard ≤ w
  t : ∀ j, a.T j ≤ w
  retained : a.both = true → ∀ j, a.W j ≤ w
  pop_mask : ∀ j d, 0 < d → d < a.p → a.P j (d+1) ≤ w
  keep_mask : a.both = true → ∀ j d, d < a.q → a.Q j (d+1) ≤ w

end Instruction
end Amplify.Fixed.Rect
