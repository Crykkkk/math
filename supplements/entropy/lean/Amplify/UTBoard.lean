import Amplify.UTTape
import Amplify.UTStationary
import Amplify.ULaws

/-! A common board on an integer interval. Coordinates are defined on all
integers but only tests within the chosen window are used. -/
noncomputable section
namespace Amplify.UT
open Classical Finset
open U (Table Rule Column Values Cost Site Edge SiteKey EdgeKey SiteLaw BridgeLaw
  RootLaw PushLaw StayLaw TailLaw bound port)
open Fixed.Rect (Stack Evidence)
variable {Q A I L : Type} {T : Table Q A I}

structure Board (T : Table Q A I) (L : Type) where
  u : ℤ → U.Site T L
  e : ℤ → Bool → U.Edge T L

abbrev St (A : Type) := Bool → List A
def loc (z : ℤ) (i : Bool) (d : ℕ) := z + (d:ℤ) * offset i
@[simp] theorem loc_zero (z : ℤ) (i : Bool) : loc z i 0 = z := by simp [loc]
theorem loc_next (z : ℤ) (i : Bool) (d : ℕ) :
    loc z i (d+1) = loc z i d + offset i := by simp [loc,add_mul,add_assoc]
theorem loc_pop (z : ℤ) (i : Bool) (d : ℕ) :
    loc (z+offset i) i d = loc z i (d+1) := by rw [loc_next]; simp [loc,add_right_comm]
theorem loc_keep (z : ℤ) (i : Bool) (d : ℕ) :
    loc (z+offset i) (!i) (d+1) = loc z (!i) d := by
  rw [loc_next]; simp [loc]; ring

/-- The transition needs only the active list(s), plus the new head. -/
structure Enabled (r : Rule Q A) (s t : St A) : Prop where
  top : ∀ d, r.active d → (s d).head? = r.top d
  pop : r.pop = true → t r.dir = (s r.dir).tail
  push : r.push = true → t (!r.dir) = r.write :: s (!r.dir)
  stay : r.moving = false → t true = s true

structure Fits (lo hi : ℤ) (r : Rule Q A) (z : ℤ) (s : St A) : Prop where
  head : z ∈ Icc lo hi
  depths : ∀ i, r.active i → ∀ d ≤ (s i).length, loc z i d ∈ Icc lo hi
  next : r.moving = true → z+offset r.dir ∈ Icc lo hi

namespace Board
variable (w : Board T L)
def stack (z : ℤ) (c : Column) (i : Bool) (s : List A) : Stack L where
  digit d := w.u (loc z i d) (.digit c i s[d]?)
  edge d := w.e (loc z i d) i (.d c i)
  incoming d := w.u (loc z i d) (.aux c i)

variable [SemilatticeSup L] [OrderBot L]

def stackEv (z : ℤ) (c : Column) (s : St A) (i : Bool) :=
  (w.stack z c i (s i)).evidence (s i).length

def evidence (both : Bool) (z : ℤ) (q : Q) (s : St A) (c : Column) :=
  w.u z (.state c q) ⊔ w.stackEv z c s true ⊔
    if both then w.stackEv z c s false else ⊥

def total (H : L → ℝ) (both : Bool) (z : ℤ) (q : Q) (s : St A) : ℝ :=
  ∑ c, condH H (w.u z (.x c)) (w.evidence both z q s c)

theorem empty (z : ℤ) (c : Column) (s : St A) (i : Bool) (h : s i = []) :
    w.stackEv z c s i = w.u z (.digit c i none) := by
  simp [stackEv,h,Stack.evidence,stack,Finset.range_one]

end Board

variable [SemilatticeSup L] [OrderBot L]
structure At (B : Cost L) (w : Board T L) (z : ℤ) : Prop where
  single : SiteLaw B (w.u z)
  bridge : ∀ i, BridgeLaw B (w.u z) (w.u (z+offset i)) (w.e z i) i
  root : ∀ i c, RootLaw B (w.u z) (w.u (z+offset (T.rule i).dir)) (w.e z (T.rule i).dir)
    (w.e (z+offset (T.rule i).dir) (!(T.rule i).dir)) i c
  push : ∀ i c, PushLaw B (w.u z) (w.u (z+offset (!(T.rule i).dir)))
    (w.e z (!(T.rule i).dir)) i c
  stationary : ∀ i c, StayLaw B (w.u z) (w.u (z+offset true)) (w.e z true) i c
  tail : ∀ i c d, TailLaw B (w.u z) (w.u (z+offset d)) (w.e z d) i c d

/-- Pair tests are transported by one common extension per interval. -/
def InBounds (H : L → ℝ) (δ : ℝ) (w : Board T L) (lo hi : ℤ) :=
  ∀ z ∈ Icc lo hi, At (bound H δ) w z

namespace InBounds
variable {H : L → ℝ} {δ : ℝ} {w : Board T L} {lo hi z : ℤ} {s : St A} {r : Rule Q A}
  (ok : InBounds H δ w lo hi)
include ok

theorem stack_background (p : Fits lo hi r z s) (i : Bool) (ha : r.active i) (c : Column) :
    (w.stack z c i (s i)).Background H δ (s i).length
      (fun d => w.u (loc z i d) (.x c)) := by
  constructor
  · intro d hd
    exact (ok _ (p.depths i ha d hd)).single.2.2.1 c i _
  · intro d hd
    rw [loc_next]
    exact ((ok _ (p.depths i ha d hd.le)).bridge i).1 c

theorem stack_bridge (p : Fits lo hi r z s) (i : Bool) (ha : r.active i) (c : Column) (d : ℕ)
    (hd : d < (s i).length) :
    condH H ((w.stack z c i (s i)).incoming (d+1))
      ((w.stack z c i (s i)).edge d) ≤ δ := by
  simp only [Board.stack,loc_next]
  exact ((ok _ (p.depths i ha d hd.le)).bridge i).2 c

theorem entry (sh : Shannon H) (hz : z ∈ Icc lo hi) (e : s false = []) :
    w.total H false z T.entry s ≤ w.total H true z T.entry s + 3*δ := by
  let f (b : Bool) (c : Col) := condH H (w.u z (.x c)) (w.evidence b z T.entry s c)
  have one (c : Col) : f false c ≤ f true c + δ := by
    let a := w.u z (.state c T.entry) ⊔ w.stackEv z c s true
    let u := w.u z (.digit c false none)
    have h : condH H u a ≤ δ := sh.charge ((ok _ hz).single.2.2.2.2 c) le_sup_left
    have b := sh.via (w.u z (.x c)) u a
    rw [sup_comm u a] at b
    simp only [f,Board.evidence,if_true,Bool.false_eq_true,if_false,sup_bot_eq,w.empty z c s false e]
    change condH H _ a ≤ condH H _ (a ⊔ u) + δ
    linarith only [h,b]
  have h := sum_le_sum (s:=univ) (fun c _ => one c)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simpa only [Nat.cast_ofNat] using h

end InBounds

variable [Fintype Q] [Fintype A] [Fintype I]

def Board.packets (w : Board T L) := fun z => U.packet (w.u z)

def Spatial (H : L → ℝ) (δ : ℝ) (w : Board T L) (lo hi : ℤ) :=
  ∀ a b, lo ≤ a → a ≤ b → b ≤ hi →
    tc H (Icc a b) w.packets ≤ ((Icc a b).card:ℝ)*δ

theorem Board.full (w : Board T L) (z : ℤ) : U.frames (w.u z) ≤ w.packets z :=
  Finset.sup_le fun i _ => le_sup (f:=w.u z) (mem_univ (U.SiteKey.x (T:=T) i))

end Amplify.UT
