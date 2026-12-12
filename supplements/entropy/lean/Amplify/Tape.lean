import Amplify.Good
import Amplify.Correlation

/-! Tape geometry and the local hypotheses on an unfolded template.
The two old and two new stacks are indexed by a *common* spatial coordinate.
At each time their two depth-zero symbols are both at the head. -/
noncomputable section
namespace Amplify
open Finset

variable {Q A L : Type}

@[simp] theorem offset_flip (i : Bool) : offset (!i) = -offset i := by
  cases i <;> simp [offset]

@[simp] theorem return_step (z : ℤ) (i : Bool) :
    z + offset i + offset (!i) = z := by rw [offset_flip]; omega

theorem offset_ne (z : ℤ) (i : Bool) : z ≠ z + offset i := by
  cases i <;> simp [offset]

def window (t : ℕ) : Finset ℤ := Icc (-(t:ℤ) - 1) ((t:ℤ) + 1)

theorem window_size (t : ℕ) : ((window t).card:ℝ) ≤ 2*((t:ℝ)+2) := by
  have h : (window t).card ≤ 2*(t+2) := by rw [window, Int.card_Icc]; omega
  exact_mod_cast h

def Located (t : ℕ) (z : ℤ) (x : Config Q A) : Prop :=
  -(t:ℤ) ≤ z - ((x.stack false).length:ℤ) ∧
    z + ((x.stack true).length:ℤ) ≤ (t:ℤ) ∧
    (x.stack false).length + (x.stack true).length ≤ t

def Within (t : ℕ) (z : ℤ) (i : Bool) (l : List A) : Prop :=
  ∀ k : ℕ, k ≤ l.length → z + (k:ℤ) * offset i ∈ window t

variable {t : ℕ} {z : ℤ} {x : Config Q A} {i : Bool} {l : List A}

theorem Located.head (p : Located t z x) : z ∈ window t := by
  rw [window, mem_Icc]; unfold Located at p; omega

theorem Located.adj (p : Located t z x) (i : Bool) : z + offset i ∈ window t := by
  rw [window, mem_Icc]; unfold Located at p
  cases i <;> simp [offset] <;> omega

theorem Located.fits (p : Located t z x) (i : Bool) : Within t z i (x.stack i) := by
  intro k hk
  rw [window, mem_Icc]; unfold Located at p
  cases i <;> simp [offset] <;> omega

theorem Located.move (p : Located t z x) (a : Act Q A) :
    Located (t+1) (z+offset a.s) (x.move a) := by
  unfold Located at *
  cases a with
  | mk q s b =>
    cases s <;> simp [Config.move, offset, List.length_tail] <;> omega

theorem Within.here (p : Within t z i l) : z ∈ window t := by
  simpa using p 0 (Nat.zero_le _)

theorem Within.next {a : A} (p : Within t z i (a::l)) :
    Within t (z+offset i) i l := by
  intro k hk
  have u := p (k+1) (by simpa)
  push_cast at u
  rwa [show z + offset i + (k:ℤ) * offset i = z + ((k:ℤ)+1) * offset i by ring]

def side (h z : ℤ) : Bool := decide (h < z)

@[simp] theorem side_adj (z : ℤ) (i : Bool) : side z (z+offset i) = i := by
  cases i <;> simp [side, offset]

theorem side_next {h : ℤ} (d : side h z = i) :
    z + offset i ≠ h ∧ side h (z+offset i) = i := by
  cases i <;> simp [side, offset] at d ⊢ <;> omega

structure Tape (Q A L : Type) where
  u : ℤ → Site Q A L
  e : ℤ → Bool → Edge Q A L

variable [SemilatticeSup L] [OrderBot L]

namespace Tape
variable (T : Tape Q A L)

def cells (j : Col) (I : Finset ℤ) : L := I.sup fun b => T.u b (.frame j)
def sources (c : Col) (I : Finset ℤ) : L := I.sup fun b => src (T.u b) c

def stack (j : Col) (i : Bool) (z : ℤ) : List A → L
  | [] => T.u z (.digit j i none)
  | a::l => T.u z (.digit j i (some a)) ⊔ T.e z i (.d j i) ⊔
      stack j i (z+offset i) l

def ev (z : ℤ) (x : Config Q A) (j : Col) : L :=
  T.u z (.state j x.q) ⊔ T.stack j false z (x.stack false) ⊔
    T.stack j true z (x.stack true)

def evPair (z : ℤ) (x : Config Q A) (c : Col) : L :=
  pairAt c (T.ev z x)

def stackPair (c : Col) (i : Bool) (z : ℤ) (l : List A) : L :=
  pairAt c fun j => T.stack j i z l

def bits (H : L → ℝ) (z : ℤ) (x : Config Q A) (j : Col) : ℝ :=
  condH H (T.u z (.frame j)) (T.ev z x j)

def total (H : L → ℝ) (z : ℤ) (x : Config Q A) : ℝ :=
  ∑ j : Col, T.bits H z x j

def center (z : ℤ) (r : Guard Q A) (a : Act Q A) (c : Col) : L :=
  T.e z a.s (.t r c) ⊔ T.u z (.w r c)

/-- At the new head the individual tail mask is purposely omitted. -/
def masks (z : ℤ) (r : Guard Q A) (a : Act Q A) (c : Col) (b : ℤ) : L :=
  if b = z then T.center z r a c
  else if b = z + offset a.s then ⊥ else T.u b (.p r c (side z b))

def allMasks (t : ℕ) (z : ℤ) (r : Guard Q A) (a : Act Q A) (c : Col) : L :=
  (window t).sup (T.masks z r a c)

section
omit [OrderBot L]
theorem stack_head (j : Col) (i : Bool) (z : ℤ) (l : List A) :
    T.u z (.digit j i l.head?) ≤ T.stack j i z l := by
  cases l with
  | nil => simp [stack]
  | cons b ls => exact le_sup_left.trans le_sup_left

theorem ev_guard (z : ℤ) (x : Config Q A) (j : Col) :
    test (T.u z) x.guard j ≤ T.ev z x j :=
  sup_le_sup (sup_le_sup le_rfl (T.stack_head j false z (x.stack false)))
    (T.stack_head j true z (x.stack true))

theorem pair_guard (z : ℤ) (x : Config Q A) (c : Col) :
    guardPair (T.u z) x.guard c ≤ T.evPair z x c :=
  sup_le_sup (T.ev_guard _ _ _) (T.ev_guard _ _ _)


theorem ev_stack (z : ℤ) (x : Config Q A) (j : Col) (i : Bool) :
    T.stack j i z (x.stack i) ≤ T.ev z x j := by
  cases i
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

theorem pair_stack (z : ℤ) (x : Config Q A) (c : Col) (i : Bool) :
    T.stackPair c i z (x.stack i) ≤ T.evPair z x c :=
  sup_le_sup (T.ev_stack _ _ _ _) (T.ev_stack _ _ _ _)

end
theorem sources_eq (c : Col) (I : Finset ℤ) :
    T.sources c I = T.cells (first c) I ⊔ T.cells (second c) I :=
  sup_pair I _ _

theorem src_mem {I : Finset ℤ} (hz : z ∈ I) (c : Col) :
    src (T.u z) c ≤ T.sources c I := Finset.le_sup (f:=fun b => src (T.u b) c) hz

theorem center_mem (p : Located t z x) (a : Act Q A) (c : Col) :
    T.center z x.guard a c ≤ T.allMasks t z x.guard a c := by
  simpa [masks] using (le_sup (f:=T.masks z x.guard a c) p.head)

theorem mask_mem {a : Act Q A} {b : ℤ} (hb : b ∈ window t) (ne : b ≠ z) (ne' : b ≠ z + offset a.s)
    (dir : side z b = i) (r : Guard Q A) (c : Col) :
    T.u b (.p r c i) ≤ T.allMasks t z r a c := by
  simpa [masks, ne, ne', dir] using (le_sup (f:=T.masks z r a c) hb)

end Tape

variable [Fintype Q] [Fintype A]

structure Local (M : Machine Q A) (T : Tape Q A L) (H : L → ℝ) (ε : ℝ)
    (t : ℕ) : Prop where
  one : ∀ z ∈ window t, SiteOK H ε (T.u z)
  bridge : ∀ z ∈ window t, ∀ i, BridgeOK H ε (T.u z) (T.u (z+offset i)) (T.e z i) i
  root : ∀ z ∈ window t, ∀ r a c, M.action r = some a →
    RootOK H ε (T.u z) (T.u (z+offset a.s)) (T.e z a.s) (T.e (z+offset a.s) (!a.s)) r a c
  push : ∀ z ∈ window t, ∀ r a c, M.action r = some a →
    PushOK H ε (T.u z) (T.u (z+offset (!a.s))) (T.e z (!a.s)) r a c
  tail : ∀ z ∈ window t, ∀ r a c i, M.action r = some a →
    TailOK H ε (T.u z) (T.u (z+offset i)) (T.e z i) r c i
  corr : tc H (window t) (fun b => packet (T.u b)) ≤ (2*((t:ℝ)+2))*ε

end Amplify
