import Amplify.FixedRectDelivery

/-! Absolute tape coordinates, concrete stack evidence, and placement
masks for rectangular transitions. The old sites run from -q through p in
the chosen orientation. Adding the new head enlarges this to max(p,1).
For right-only rules q=0 and the retained evidence and masks are omitted. -/
noncomputable section
namespace Amplify.Fixed.Rect
open Finset
variable {L : Type} [SemilatticeSup L] [OrderBot L] {H : L → ℝ} {δ : ℝ}
  {k l m n : ℕ}

def Evidence.top (a : Evidence L) (both : Bool) :=
  a.state ⊔ a.pop.digit 0 ⊔ if both then a.keep.digit 0 else ⊥

theorem Evidence.top_le (a : Evidence L) (both : Bool) (p q : ℕ) :
    a.top both ≤ a.obs both p q := by
  unfold top obs
  refine sup_le_sup (sup_le_sup le_rfl (a.pop.digit_le (Nat.zero_le _))) ?_
  split
  · exact a.keep.digit_le (Nat.zero_le _)
  · exact le_rfl

structure Tape (L : Type) (k l : ℕ) where
  pat : Pattern k l
  h : ℤ
  dir : Bool
  p : ℕ
  q : ℕ
  both : Bool
  oneSided : both = false → q = 0
  frame : ℤ → Column → L
  packet : ℤ → L
  old : Column → Evidence L
  next : Fin l → Column → Evidence L
  T : Column → Fin l → L
  W : Column → Fin l → L
  P : Column → Fin l → ℕ → L
  Q : Column → Fin l → ℕ → L

namespace Tape
variable (a : Tape L k l)

def span := max a.p 1 + a.q + 1
def left := if a.dir then a.h - a.q else a.h - ↑(max a.p 1)
def right := if a.dir then a.h + ↑(max a.p 1) else a.h + a.q
def sites := Icc a.left a.right
def y := a.h + offset a.dir
def popPos (i : ℕ) := a.h + (i:ℤ) * offset a.dir
def keepPos (i : ℕ) := a.h - (i:ℤ) * offset a.dir
def index (z : ℤ) := (z - a.h) * offset a.dir

section Geometry
omit [SemilatticeSup L] [OrderBot L]

theorem span_eq : a.sites.card = a.span := by
  rw [sites,Int.card_Icc]
  cases d : a.dir <;> simp [left,right,d,span] <;> omega

theorem pop_mem (i : ℕ) (hi : i ≤ max a.p 1) : a.popPos i ∈ a.sites := by
  cases d : a.dir <;> simp [sites,left,right,popPos,offset,d] <;> omega
theorem keep_mem (i : ℕ) (hi : i ≤ a.q) : a.keepPos i ∈ a.sites := by
  cases d : a.dir <;> simp [sites,left,right,keepPos,offset,d] <;> omega
theorem old_mem : a.h ∈ a.sites := by simpa [popPos] using a.pop_mem 0 (by omega)
theorem new_mem : a.y ∈ a.sites := by simpa [popPos,y] using a.pop_mem 1 (by omega)
theorem old_length : a.p+a.q+1 ≤ a.span := by unfold span; omega
theorem new_length : (a.p-1)+(a.q+1)+1 ≤ a.span := by unfold span; omega

@[simp] theorem index_pop (i : ℕ) : a.index (a.popPos i) = i := by
  cases d : a.dir <;> simp [index,popPos,offset,d]
@[simp] theorem index_keep (i : ℕ) : a.index (a.keepPos i) = -(i:ℤ) := by
  cases d : a.dir <;> simp [index,keepPos,offset,d]
@[simp] theorem index_old : a.index a.h = 0 := by simp [index]
@[simp] theorem index_new : a.index a.y = 1 := by
  cases d : a.dir <;> simp [index,y,offset,d]

end Geometry

def central (c : Column) := univ.sup fun j => a.T c j ⊔ if a.both then a.W c j else ⊥
def mask (c : Column) (z : ℤ) :=
  let d := a.index z
  if d = 0 then a.central c else if d = 1 then ⊥ else
    if 0 < d then univ.sup fun j => a.P c j d.toNat
    else univ.sup fun j => a.Q c j (-d).toNat

theorem central_eq (c : Column) : a.mask c a.h = a.central c := by simp [mask]
theorem skip (c : Column) : a.mask c a.y = ⊥ := by simp [mask]
theorem pop_mask (c : Column) (j : Fin l) (d : ℕ) (hd : 0 < d) :
    a.P c j (d+1) ≤ a.mask c (a.popPos (d+1)) := by
  have h : ((↑(d+1) : ℤ)) ≠ 1 := by omega
  simp only [mask,index_pop,if_neg h,if_neg (show (↑(d+1) : ℤ) ≠ 0 by omega),
    if_pos (show 0 < (↑(d+1) : ℤ) by omega),Int.toNat_natCast]
  exact le_sup (f:=fun i => a.P c i (d+1)) (mem_univ j)
theorem keep_mask (c : Column) (j : Fin l) (d : ℕ) :
    a.Q c j (d+1) ≤ a.mask c (a.keepPos (d+1)) := by
  simp only [mask,index_keep,if_neg (show -(↑(d+1) : ℤ) ≠ 0 by omega),
    if_neg (show -(↑(d+1) : ℤ) ≠ 1 by omega),
    if_neg (show ¬ 0 < -(↑(d+1) : ℤ) by omega),neg_neg,Int.toNat_natCast]
  exact le_sup (f:=fun i => a.Q c i (d+1)) (mem_univ j)

def guard (c : Column) := univ.sup (fun i => (a.old (a.pat.src c i)).top a.both)
def inst (c : Column) : Instruction L k l where
  both := a.both
  p := a.p
  q := a.q
  old := a.old ∘ a.pat.src c
  next j := a.next j (a.pat.dst c j)
  guard := a.guard c
  T := a.T c
  W := a.W c
  P := a.P c
  Q := a.Q c

def move : Move L k l where
  pat := a.pat
  sites := a.sites
  h := a.h
  y := a.y
  oldMem := a.old_mem
  newMem := a.new_mem
  diff := by cases d : a.dir <;> simp [y,offset,d]
  frame := a.frame
  packet := a.packet
  old c := (a.old c).obs a.both a.p a.q
  next j c := (a.next j c).obs a.both (a.p-1) (a.q+1)
  mask := a.mask
  guard := a.guard

theorem covered (c : Column) : a.guard c ≤ univ.sup (a.move.E c) :=
  sup_mono_on (fun i _ => (a.old (a.pat.src c i)).top_le _ _ _)

theorem central_le (c : Column) : a.central c ≤ a.move.G c := by
  rw [← central_eq]
  exact le_sup (f:=a.mask c) a.old_mem

theorem t_le (c : Column) (j : Fin l) : a.T c j ≤ a.central c :=
  le_sup_left.trans (le_sup (f:=fun i => a.T c i ⊔ if a.both then a.W c i else ⊥)
    (mem_univ j))

theorem w_le (c : Column) (j : Fin l) (hb : a.both = true) : a.W c j ≤ a.central c := by
  unfold central
  simp only [if_pos hb]
  exact le_sup_right.trans (le_sup (f:=fun i => a.T c i ⊔ a.W c i) (mem_univ j))

theorem local_instruction (c : Column) (size : a.span ≤ m)
    (h : (a.inst c).Rules H δ) :
    (a.inst c).Local H δ m (univ.sup (a.move.E c) ⊔ a.move.G c) where
  toRules := h
  length := a.old_length.trans size
  newLength _ := a.new_length.trans size
  old i := (le_sup (f:=a.move.E c) (mem_univ i)).trans le_sup_left
  guard := (a.covered c).trans le_sup_left
  t j := ((a.t_le c j).trans (a.central_le c)).trans le_sup_right
  retained hb j := ((a.w_le c j hb).trans (a.central_le c)).trans le_sup_right
  pop_mask j d hd hd' := by
    have hu := a.pop_mem (d+1) (le_trans hd' (le_max_left _ _))
    exact ((a.pop_mask c j d hd).trans (le_sup (f:=a.mask c) hu)).trans le_sup_right
  keep_mask _ j d hd :=
    ((a.keep_mask c j d).trans (le_sup (f:=a.mask c) (a.keep_mem _ hd))).trans le_sup_right

theorem stack_delivery (c : Column) (size : a.span ≤ m) (h : (a.inst c).Rules H δ) :
    Delivery H δ m k (univ.sup (a.move.E c) ⊔ a.move.G c) (a.move.F c) :=
  (a.local_instruction c size h).delivery

end Tape
end Amplify.Fixed.Rect
