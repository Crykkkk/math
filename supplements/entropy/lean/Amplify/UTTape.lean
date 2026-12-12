import Amplify.UTMove

/-! Translation of moving heads, including one-sided moves. For a
push-only move the absent pop stack uses a constant bottom readout.
The frame and mask tests still use both sites in the central block. -/
noncomputable section
namespace Amplify.UT
open Finset
open Fixed.Rect (Reads Delivery Evidence Instruction Stack)
variable {L : Type} [SemilatticeSup L] [OrderBot L] {H : L → ℝ} {δ : ℝ}
  {k l m n : ℕ}

structure Tape (L : Type) (k l : ℕ) where
  src : Col → Fin k → Col
  dst : Col → Fin l → Col
  src_inj : ∀ c, Function.Injective (src c)
  src_rot : ∀ i, Function.Bijective (fun c => src c i)
  dst_rot : ∀ j, Function.Bijective (fun c => dst c j)
  h : ℤ
  dir : Bool
  p : ℕ
  q : ℕ
  both : Bool
  oneSided : both = false → q = 0
  frame : ℤ → Col → L
  packet : ℤ → L
  old : Fin k → Col → Evidence L
  next : Fin l → Col → Evidence L
  T : Col → Fin l → L
  W : Col → Fin l → L
  P : Col → Fin l → ℕ → L
  Q : Col → Fin l → ℕ → L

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

def central (c : Col) := univ.sup fun j => a.T c j ⊔ if a.both then a.W c j else ⊥
def mask (c : Col) (z : ℤ) :=
  let d := a.index z
  if d = 0 then a.central c else if d = 1 then ⊥ else
    if 0 < d then univ.sup fun j => a.P c j d.toNat
    else univ.sup fun j => a.Q c j (-d).toNat

theorem central_eq (c : Col) : a.mask c a.h = a.central c := by simp [mask]
theorem skip (c : Col) : a.mask c a.y = ⊥ := by simp [mask]
theorem pop_mask (c : Col) (j : Fin l) (d : ℕ) (hd : 0 < d) :
    a.P c j (d+1) ≤ a.mask c (a.popPos (d+1)) := by
  have h : ((↑(d+1) : ℤ)) ≠ 1 := by omega
  simp only [mask,index_pop,if_neg h,if_neg (show (↑(d+1) : ℤ) ≠ 0 by omega),
    if_pos (show 0 < (↑(d+1) : ℤ) by omega),Int.toNat_natCast]
  exact le_sup (f:=fun i => a.P c i (d+1)) (mem_univ j)
theorem keep_mask (c : Col) (j : Fin l) (d : ℕ) :
    a.Q c j (d+1) ≤ a.mask c (a.keepPos (d+1)) := by
  simp only [mask,index_keep,if_neg (show -(↑(d+1) : ℤ) ≠ 0 by omega),
    if_neg (show -(↑(d+1) : ℤ) ≠ 1 by omega),
    if_neg (show ¬ 0 < -(↑(d+1) : ℤ) by omega),neg_neg,Int.toNat_natCast]
  exact le_sup (f:=fun i => a.Q c i (d+1)) (mem_univ j)

def guard (c : Col) := univ.sup (fun i => (a.old i (a.src c i)).top a.both)
def inst (c : Col) : Instruction L k l where
  both := a.both
  p := a.p
  q := a.q
  old i := a.old i (a.src c i)
  next j := a.next j (a.dst c j)
  guard := a.guard c
  T := a.T c
  W := a.W c
  P := a.P c
  Q := a.Q c

def move : Move L k l where
  src := a.src
  dst := a.dst
  src_inj := a.src_inj
  src_rot := a.src_rot
  dst_rot := a.dst_rot
  sites := a.sites
  h := a.h
  y := a.y
  oldMem := a.old_mem
  newMem := a.new_mem
  frame := a.frame
  packet := a.packet
  old i c := (a.old i c).obs a.both a.p a.q
  next j c := (a.next j c).obs a.both (a.p-1) (a.q+1)
  mask := a.mask
  guard := a.guard

theorem covered (c : Col) : a.guard c ≤ univ.sup (a.move.E c) :=
  sup_mono_on (fun i _ => (a.old i (a.src c i)).top_le _ _ _)

theorem central_le (c : Col) : a.central c ≤ a.move.G c := by
  rw [← central_eq]
  exact le_sup (f:=a.mask c) a.old_mem

theorem t_le (c : Col) (j : Fin l) : a.T c j ≤ a.central c :=
  le_sup_left.trans (le_sup (f:=fun i => a.T c i ⊔ if a.both then a.W c i else ⊥)
    (mem_univ j))

theorem w_le (c : Col) (j : Fin l) (hb : a.both = true) : a.W c j ≤ a.central c := by
  unfold central
  simp only [if_pos hb]
  exact le_sup_right.trans (le_sup (f:=fun i => a.T c i ⊔ a.W c i) (mem_univ j))

theorem local_instruction (c : Col) (size : a.span ≤ m)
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

theorem stack_delivery (c : Col) (size : a.span ≤ m) (h : (a.inst c).Rules H δ) :
    Delivery H δ m k (univ.sup (a.move.E c) ⊔ a.move.G c) (a.move.F c) :=
  (a.local_instruction c size h).delivery

/-- All tests refer to the individual column or slot that appears in the
instruction. The estimation uses a joint mask and a joint decoder, never
separate decoders for the different destination slots. -/
structure Tests (H : L → ℝ) (δ : ℝ) : Prop where
  full : ∀ t ∈ a.sites, a.move.frames t ≤ a.packet t
  within : ∀ t ∈ a.sites, tc H univ (a.frame t) ≤ δ
  state : ∀ i c, condH H (a.old i c).state (a.frame a.h c) ≤ δ
  popped : ∀ i c, (a.old i c).pop.Background H δ a.p (fun d => a.frame (a.popPos d) c)
  retained : a.both = true →
    ∀ i c, (a.old i c).keep.Background H δ a.q (fun d => a.frame (a.keepPos d) c)
  central : ∀ c, mi H (a.central c) (a.move.srcAt c a.h ⊔ a.move.srcAt c a.y) ≤ δ ∧
    condH H (a.central c) (a.move.frames a.h ⊔ a.move.frames a.y) ≤ δ
  side : ∀ c t, t ∈ a.sites → t ≠ a.h → t ≠ a.y →
    mi H (a.mask c t) (a.move.srcAt c t) ≤ δ ∧ condH H (a.mask c t) (a.move.frames t) ≤ δ
  decoder : ∀ c, condH H (univ.sup (a.move.X c))
    (a.guard c ⊔ univ.sup (a.T c) ⊔ univ.sup (a.move.Y c)) ≤ δ
  rules : ∀ c, (a.inst c).Rules H δ

namespace Tests
variable {a} (d : a.Tests H δ)
include d

theorem source (size : a.span ≤ m) (i : Fin k) (c : Col) :
    Reads H δ (3*m) (a.move.old i c) (a.move.cells c) := by
  have h (t : ℤ) (ht : t ∈ a.sites) : a.frame t c ≤ a.move.cells c :=
    le_sup (f:=fun z => a.frame z c) ht
  refine (a.old i c).reads a.both (a.old_length.trans size)
    (Reads.one (h a.h a.old_mem) (d.state i c)) ?_ ?_
  · exact (a.old i c).pop.from_frames (fun t => a.frame (a.popPos t) c)
      (fun i hi => h _ (a.pop_mem i (hi.trans (le_max_left _ _))))
      (d.popped i c).digit (d.popped i c).edge
  · intro both
    exact (a.old i c).keep.from_frames (fun t => a.frame (a.keepPos t) c)
      (fun i hi => h _ (a.keep_mem i hi))
      (d.retained both i c).digit (d.retained both i c).edge

theorem local_move (sh : Shannon H) (size : a.span ≤ m)
    (corr : tc H a.sites a.packet ≤ (m:ℝ)*δ) : a.move.Local H δ m where
  size := a.span_eq.le.trans size
  full := d.full
  spatial := corr
  within := d.within
  source := d.source size
  covered := a.covered
  skip _ := a.skip
  central c := by
    have h := d.central c
    rw [← a.central_eq c] at h
    exact h
  side := d.side
  decoder c := by
    have e : univ.sup (a.T c) ≤ a.mask c a.h :=
      (Finset.sup_le (fun i _ => a.t_le c i)).trans (a.central_eq c).ge
    exact sh.charge (d.decoder c) (sup_le_sup (sup_le_sup le_rfl e) le_rfl)
  delivery c := a.stack_delivery c size (d.rules c)

theorem R1 (sh : Shannon H) (nn : 0 ≤ δ) (size : a.span ≤ m)
    (corr : tc H a.sites a.packet ≤ (m:ℝ)*δ) (hk : k ≤ 3) (hl : l ≤ 3) :
    (∑ i, a.move.before H i) ≤ (∑ j, a.move.after H j) + (m:ℝ) * (4096 * δ) :=
  (d.local_move sh size corr).R1 sh nn hk hl

end Tests
end Tape
end Amplify.UT
