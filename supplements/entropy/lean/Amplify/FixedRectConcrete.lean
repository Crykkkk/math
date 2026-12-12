import Amplify.FixedRectTape

/-! R1 for actual depth-indexed stack readouts. In the finite Markov chain
the global correlation charge follows from the two-site template. The
remaining tests are on single sites and neighboring pairs. -/
noncomputable section
namespace Amplify.Fixed.Rect
open Finset

variable {L : Type} [SemilatticeSup L] [OrderBot L] {H : L → ℝ} {δ : ℝ}
    {k l m n : ℕ}

/-- Old digit and edge evidence is obtained from the frames at the
corresponding depth or the two consecutive depths. -/
structure Stack.Background (s : Stack L) (H : L → ℝ) (δ : ℝ) (n : ℕ)
    (frame : ℕ → L) : Prop where
  digit : ∀ i ≤ n, condH H (s.digit i) (frame i) ≤ δ
  edge : ∀ i < n, condH H (s.edge i) (frame i ⊔ frame (i+1)) ≤ δ

namespace Tape
variable (a : Tape L k l)

/-- All tests refer to the individual column or slot that appears in the
instruction. The estimation uses a joint mask and a joint decoder, never
separate decoders for the different destination slots. -/
structure Tests (H : L → ℝ) (δ : ℝ) : Prop where
  full : ∀ t ∈ a.sites, a.move.frames t ≤ a.packet t
  within : ∀ t ∈ a.sites, tc H univ (a.frame t) ≤ δ
  state : ∀ c, condH H (a.old c).state (a.frame a.h c) ≤ δ
  popped : ∀ c, (a.old c).pop.Background H δ a.p (fun d => a.frame (a.popPos d) c)
  retained : a.both = true →
    ∀ c, (a.old c).keep.Background H δ a.q (fun d => a.frame (a.keepPos d) c)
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

theorem source (size : a.span ≤ m) (c : Column) :
    Reads H δ (3*m) (a.move.old c) (a.move.cells c) := by
  have h (t : ℤ) (ht : t ∈ a.sites) : a.frame t c ≤ a.move.cells c :=
    le_sup (f:=fun z => a.frame z c) ht
  refine (a.old c).reads a.both (a.old_length.trans size)
    (Reads.one (h a.h a.old_mem) (d.state c)) ?_ ?_
  · exact (a.old c).pop.from_frames (fun t => a.frame (a.popPos t) c)
      (fun i hi => h _ (a.pop_mem i (hi.trans (le_max_left _ _))))
      (d.popped c).digit (d.popped c).edge
  · intro both
    exact (a.old c).keep.from_frames (fun t => a.frame (a.keepPos t) c)
      (fun i hi => h _ (a.keep_mem i hi))
      (d.retained both c).digit (d.retained both c).edge

theorem local_move (sh : Shannon H) (size : a.span ≤ m)
    (corr : tc H a.sites a.packet ≤ (m:ℝ)*δ) : a.move.Local H δ m where
  size := a.span_eq.le.trans size
  full := d.full
  spatial := corr
  within := d.within
  source := d.source size
  covered := a.covered
  skip := a.skip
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
    (corr : tc H a.sites a.packet ≤ (m:ℝ)*δ) (hk : k ≤ 4) (hl : l ≤ 16) :
    (k:ℝ) * a.move.before H ≤ (∑ j, a.move.after H j) + (m:ℝ) * (4096 * δ) :=
  (d.local_move sh size corr).R1 sh nn hk hl

theorem transition (sh : Shannon H) (size : a.span ≤ m)
    (corr : tc H a.sites a.packet ≤ (m:ℝ)*δ)
    {x : ℝ} {y : Fin l → ℝ} (hx : x ≤ a.move.before H) (hy : ∀ j, a.move.after H j ≤ y j) :
    Transition H δ k l m x y :=
  ⟨a.move,d.local_move sh size corr,hx,hy⟩

end Tests

section Chain
variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {U : Bool → Obs Ω}
    {lo hi : ℤ} (C : Chain μ U lo hi) {r : Tape (Obs C.Γ) k l}

/-- Only the active interval is charged. The chain carrying the tape may
be arbitrarily larger than this one-step interval. -/
theorem markov_corr (small : mi μ.H (U false) (U true) ≤ δ)
    (size : r.span ≤ m) (low : lo ≤ r.left) (high : r.right ≤ hi) (packet : r.packet = C.site) :
    tc C.law.H r.sites r.packet ≤ (m:ℝ)*δ := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp r.old_mem
  rw [packet,tc,sites,C.interval _ _ low (ha.trans hb) high]
  have hs : ((Icc r.left r.right).card:ℝ) ≤ m := Nat.cast_le.mpr (r.span_eq.le.trans size)
  exact (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans hs)
    (μ.shannon.mi_nonneg _ _)).trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))

theorem markov_transition (d : r.Tests C.law.H δ)
    (small : mi μ.H (U false) (U true) ≤ δ)
    (size : r.span ≤ m) (low : lo ≤ r.left) (high : r.right ≤ hi) (packet : r.packet = C.site)
    {x : ℝ} {y : Fin l → ℝ} (hx : x ≤ r.move.before C.law.H)
    (hy : ∀ j, r.move.after C.law.H j ≤ y j) :
    Transition C.law.H δ k l m x y :=
  d.transition C.law.shannon size (markov_corr C small size low high packet) hx hy

theorem markov_R1 (d : r.Tests C.law.H δ)
    (small : mi μ.H (U false) (U true) ≤ δ)
    (size : r.span ≤ m) (low : lo ≤ r.left) (high : r.right ≤ hi) (packet : r.packet = C.site)
    (hk : k ≤ 4) (hl : l ≤ 16) :
    (k:ℝ) * r.move.before C.law.H ≤ (∑ j, r.move.after C.law.H j) + (m:ℝ) * (4096 * δ) :=
  d.R1 C.law.shannon ((μ.shannon.mi_nonneg _ _).trans small) size
    (markov_corr C small size low high packet) hk hl

end Chain
end Tape
end Amplify.Fixed.Rect
