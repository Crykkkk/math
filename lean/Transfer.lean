import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring

/-!
# From translated boundary tests to the limiting moments

This file covers the finite sums and the convergence argument in Sections 6–7.
Divide both arrays by the positive reference scale B⁰ₙ before forming a Row.
Then the maximum interval mass is Bₙ / B⁰ₙ and the error has size εₙ (peak + 1).
The paper's measure normalization differs by a fixed positive constant.

Inputs left to analysis include the uniform translated identity, the reference
bin estimate, a test positive on [0,1] with a summable envelope, and reference
convergence. No sign assumption is imposed on the later moment tests.
-/

open Filter Topology

namespace TypeII.Transfer

noncomputable section

/-- Two positive finite arrays on a common real grid. Only the unknown array
needs the one-sided support condition. Zero entries can occur anywhere. -/
structure Row where
  idx : Finset ℕ
  x : ℕ → ℝ
  p : ℕ → ℝ
  b : ℕ → ℝ
  hp : ∀ j ∈ idx, 0 ≤ p j
  hb : ∀ j ∈ idx, 0 ≤ b j
  support : ∀ j ∈ idx, p j ≠ 0 → 0 ≤ x j

namespace Row

def bin (r : Row) (w : ℕ → ℝ) (k : ℤ) : ℝ :=
  ∑ j ∈ r.idx with ⌊r.x j⌋ = k, w j

def test (r : Row) (w : ℕ → ℝ) (f : ℝ → ℝ) (T : ℤ) : ℝ :=
  ∑ j ∈ r.idx, w j * f (r.x j - T)

theorem nonneg_bin (r : Row) (k : ℤ) : 0 ≤ r.bin r.p k :=
  Finset.sum_nonneg fun j hj => r.hp j (Finset.mem_filter.mp hj).1

/-- The supremum over all integer intervals is attained at a nonnegative
integer, including in the degenerate case of a zero array. -/
theorem exists_peak (r : Row) :
    ∃ T : ℤ, 0 ≤ T ∧ ∀ k : ℤ, r.bin r.p k ≤ r.bin r.p T := by
  let K := insert (0 : ℤ) ((r.idx.image (fun j => ⌊r.x j⌋)).filter (0 ≤ ·))
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image K (r.bin r.p)
    ⟨0, Finset.mem_insert_self _ _⟩
  have hpos : 0 ≤ T := by
    rcases Finset.mem_insert.mp hT with h | h
    · exact le_of_eq h.symm
    · exact (Finset.mem_filter.mp h).2
  refine ⟨T, hpos, fun k => ?_⟩
  by_cases hk : k ∈ K
  · exact hmax k hk
  have hz : r.bin r.p k = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hj, hfloor⟩ := Finset.mem_filter.mp hj
    by_contra hne
    apply hk
    apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨j, hj, hfloor⟩, ?_⟩
    rw [← hfloor]
    exact Int.floor_nonneg.mpr (r.support j hj hne)
  rw [hz]
  exact r.nonneg_bin T

def peakIndex (r : Row) : ℤ := r.exists_peak.choose

def peak (r : Row) : ℝ := r.bin r.p r.peakIndex

theorem peakIndex_nonneg (r : Row) : 0 ≤ r.peakIndex :=
  r.exists_peak.choose_spec.1

theorem bin_le_peak (r : Row) (k : ℤ) : r.bin r.p k ≤ r.peak :=
  r.exists_peak.choose_spec.2 k

theorem peak_nonneg (r : Row) : 0 ≤ r.peak := r.nonneg_bin _

theorem lower_test (r : Row) (f : ℝ → ℝ) (T : ℤ) {c : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ f x) :
    c * r.bin r.p T ≤ r.test r.p f T := by
  unfold bin test
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun j => ⌊r.x j⌋ = T) r.idx)
    (fun j hj _ => mul_nonneg (r.hp j hj) (hf _)))
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hj, hk⟩ := Finset.mem_filter.mp hj
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ (r.hp j hj)
  apply hc
  rw [← hk]
  exact ⟨sub_nonneg.mpr (Int.floor_le _),
    sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le⟩

/-- The reference estimate is independent of the integer translation. -/
theorem upper_test (r : Row) (w : ℕ → ℝ) (f : ℝ → ℝ) (T : ℤ)
    (e : ℤ → ℝ) {A : ℝ} (hA : 0 ≤ A) (hw : ∀ j ∈ r.idx, 0 ≤ w j)
    (hb : ∀ k : ℤ, r.bin w k ≤ A)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e)
    (hf : ∀ x, f x ≤ e ⌊x⌋) :
    r.test w f T ≤ A * ∑' k, e k := by
  let key := fun j => ⌊r.x j⌋ - T
  let K := r.idx.image key
  have hmap : ∀ j ∈ r.idx, key j ∈ K := fun j hj => Finset.mem_image_of_mem key hj
  calc
    r.test w f T = ∑ k ∈ K, ∑ j ∈ r.idx with key j = k, w j * f (r.x j - T) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ K, A * e k := by
      apply Finset.sum_le_sum
      intro k _
      have hbin : (∑ j ∈ r.idx with key j = k, w j) ≤ A := by
        simpa only [key, sub_eq_iff_eq_add, bin] using hb (k + T)
      apply le_trans _ (mul_le_mul_of_nonneg_right hbin (he k))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj, hk⟩ := Finset.mem_filter.mp hj
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      have h := hf (r.x j - T)
      rw [Int.floor_sub_intCast, show ⌊r.x j⌋ - T = k from hk] at h
      exact h
    _ = A * ∑ k ∈ K, e k := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum K (fun k _ => he k)) hA

end Row

/-- A single positive test and its shifted discrepancy control the maximum
of the unknown bin masses. The discrepancy may depend on that maximum. -/
theorem bin_control (R : ℕ → Row) (f : ℝ → ℝ) (e : ℤ → ℝ)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hf : ∀ x, 0 ≤ f x) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ f x)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e) (henv : ∀ x, f x ≤ e ⌊x⌋)
    (href : ∀ᶠ n in atTop, ∀ k : ℤ, (R n).bin (R n).b k ≤ A)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hid : ∀ᶠ n in atTop, ∀ T : ℤ, 0 ≤ T →
      |(R n).test (R n).p f T - (R n).test (R n).b f T| ≤ ε n * ((R n).peak + 1)) :
    ∀ᶠ n in atTop, (R n).peak ≤ (2 * (A * ∑' k, e k) + c) / c := by
  filter_upwards [href, hid, hε.eventually_lt_const (half_pos hc)] with n hb hi hsmall
  let r := R n
  have hlow : c * r.peak ≤ r.test r.p f r.peakIndex :=
    r.lower_test f r.peakIndex hf hpos
  have hu := r.upper_test r.b f r.peakIndex e hA r.hb hb he hs henv
  have hdiff := (abs_sub_le_iff.mp (hi r.peakIndex r.peakIndex_nonneg)).1
  have herr := mul_le_mul_of_nonneg_right hsmall.le
    (add_nonneg r.peak_nonneg (zero_le_one' ℝ))
  change r.peak ≤ _
  apply (le_div_iff₀ hc).mpr
  change r.test r.p f r.peakIndex - r.test r.b f r.peakIndex ≤ ε n * (r.peak + 1) at hdiff
  linarith

/-- Once the maximum is bounded, the error for any second test converges to
zero. Its unshifted limit is determined by the reference array. -/
theorem transfer_moment (R : ℕ → Row) (f : ℝ → ℝ) {H L : ℝ}
    (hpeak : ∀ᶠ n in atTop, (R n).peak ≤ H)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hid : ∀ᶠ n in atTop,
      |(R n).test (R n).p f 0 - (R n).test (R n).b f 0| ≤ ε n * ((R n).peak + 1))
    (href : Tendsto (fun n => (R n).test (R n).b f 0) atTop (𝓝 L)) :
    Tendsto (fun n => (R n).test (R n).p f 0) atTop (𝓝 L) := by
  have hbound : Tendsto (fun n => |ε n| * (H + 1)) atTop (𝓝 0) := by
    simpa using hε.abs.mul_const (H + 1)
  have hd : Tendsto (fun n => (R n).test (R n).p f 0 - (R n).test (R n).b f 0)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ hbound
    filter_upwards [hid, hpeak] with n hi hp
    exact hi.trans (mul_le_mul (le_abs_self _) (by linarith)
      (add_nonneg (R n).peak_nonneg zero_le_one) (abs_nonneg _))
  simpa using hd.add href

/-- A signed test can be replaced by any cutoff agreeing on the selected
integer bins. The error is bounded by the tail of the summable envelope.
This formulation permits continuous cutoffs with no jumps at grid points. -/
theorem Row.cutoff_error (r : Row) (w : ℕ → ℝ) (f g : ℝ → ℝ)
    (S : Finset ℤ) (e : ℤ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hw : ∀ j ∈ r.idx, 0 ≤ w j) (hb : ∀ k, r.bin w k ≤ H)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e)
    (hag : ∀ x, ⌊x⌋ ∈ S → g x = f x)
    (hdom : ∀ x, |f x - g x| ≤ e ⌊x⌋) :
    |r.test w f 0 - r.test w g 0| ≤ H * ((∑' k, e k) - ∑ k ∈ S, e k) := by
  let core : ℤ → ℝ := fun k => if k ∈ S then e k else 0
  have hout : ∀ k ∉ S, core k = 0 := by
    intro k hk
    simp [core, hk]
  have hcore : Summable core := summable_of_ne_finset_zero hout
  have hcore_sum : (∑' k, core k) = ∑ k ∈ S, e k := by
    rw [tsum_eq_sum hout]
    exact Finset.sum_congr rfl (fun k hk => if_pos hk)
  have htail : ∀ k, 0 ≤ e k - core k := by
    intro k
    by_cases hk : k ∈ S
    · simp [core, hk]
    · simpa [core, hk] using he k
  have henv : ∀ x, |f x - g x| ≤ e ⌊x⌋ - core ⌊x⌋ := by
    intro x
    by_cases hx : ⌊x⌋ ∈ S
    · simp [core, hx, hag x hx]
    · simpa [core, hx] using hdom x
  calc
    _ ≤ r.test w (fun x => |f x - g x|) 0 := by
      unfold Row.test
      rw [← Finset.sum_sub_distrib]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw j hj)]
    _ ≤ H * ∑' k, (e k - core k) :=
      r.upper_test w (fun x => |f x - g x|) 0 (fun k => e k - core k)
        hH hw hb htail (hs.sub hcore) henv
    _ = _ := by rw [hs.tsum_sub hcore, hcore_sum]

/-- Fix a subsequence on which every compact cutoff has a limiting value.
If the uncut finite tests converge to L, the cutoff values also tend to L
as the finite set of bins increases. No common dominating measure is needed. -/
theorem limit_of_cutoffs (R : ℕ → Row) (f : ℝ → ℝ)
    (g : Finset ℤ → ℝ → ℝ) (e : ℤ → ℝ) (m : Finset ℤ → ℝ)
    {H L : ℝ} (hH : 0 ≤ H) (hpeak : ∀ᶠ n in atTop, (R n).peak ≤ H)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e)
    (hag : ∀ S x, ⌊x⌋ ∈ S → g S x = f x)
    (hdom : ∀ S x, |f x - g S x| ≤ e ⌊x⌋)
    (hcut : ∀ S, Tendsto (fun n => (R n).test (R n).p (g S) 0) atTop (𝓝 (m S)))
    (hfull : Tendsto (fun n => (R n).test (R n).p f 0) atTop (𝓝 L)) :
    Tendsto m atTop (𝓝 L) := by
  have hsum : Tendsto (fun S : Finset ℤ => ∑ k ∈ S, e k)
      atTop (𝓝 (∑' k, e k)) := hs.hasSum
  have htail : Tendsto (fun S : Finset ℤ => H * ((∑' k, e k) - ∑ k ∈ S, e k))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ∑' k, e k)).sub hsum).const_mul H
  have herr : Tendsto (fun S => L - m S) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun S => abs_nonneg _) _ htail
    apply Eventually.of_forall
    intro S
    apply le_of_tendsto (hfull.sub (hcut S)).abs
    filter_upwards [hpeak] with n hn
    exact (R n).cutoff_error (R n).p f (g S) S e hH (R n).hp
      (fun k => ((R n).bin_le_peak k).trans hn) he hs (hag S) (hdom S)
  simpa using (tendsto_const_nhds (x := L)).sub herr

/-- A limiting moment equals its reference value. Here m S is the integral
against the vague limit of a cutoff of f and M is its integral of f itself.
The assumption htarget is a statement only about that fixed limiting measure.
In applications it follows by dominated convergence. -/
theorem limiting_identity (R : ℕ → Row) (f : ℝ → ℝ)
    (g : Finset ℤ → ℝ → ℝ) (e : ℤ → ℝ) (m : Finset ℤ → ℝ)
    {H M L : ℝ} (hH : 0 ≤ H) (hpeak : ∀ᶠ n in atTop, (R n).peak ≤ H)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e)
    (hag : ∀ S x, ⌊x⌋ ∈ S → g S x = f x)
    (hdom : ∀ S x, |f x - g S x| ≤ e ⌊x⌋)
    (hcut : ∀ S, Tendsto (fun n => (R n).test (R n).p (g S) 0) atTop (𝓝 (m S)))
    (htarget : Tendsto m atTop (𝓝 M))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hid : ∀ᶠ n in atTop,
      |(R n).test (R n).p f 0 - (R n).test (R n).b f 0| ≤ ε n * ((R n).peak + 1))
    (href : Tendsto (fun n => (R n).test (R n).b f 0) atTop (𝓝 L)) : M = L :=
  tendsto_nhds_unique htarget (limit_of_cutoffs R f g e m hH hpeak he hs hag hdom hcut
    (transfer_moment R f hpeak ε hε hid href))

open MeasureTheory
open scoped ENNReal

/-- Integrability for the vague limit also follows from compact tests.
Apply the finite-array upper bound to the absolute cutoffs, pass to their
limits, then use Fatou along a cofinal sequence of finite sets. -/
theorem integrable_of_cutoffs (R : ℕ → Row) (f : ℝ → ℝ) (μ : Measure ℝ)
    (g : Finset ℤ → ℝ → ℝ) (e : ℤ → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hpeak : ∀ᶠ n in atTop, (R n).peak ≤ H)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e)
    (hag : ∀ S x, ⌊x⌋ ∈ S → g S x = f x)
    (henv : ∀ S x, ‖g S x‖ ≤ e ⌊x⌋)
    (hgi : ∀ S, Integrable (g S) μ)
    (hcut : ∀ S, Tendsto (fun n => (R n).test (R n).p (fun x => ‖g S x‖) 0)
      atTop (𝓝 (∫ x, ‖g S x‖ ∂μ))) : Integrable f μ := by
  have hmass : ∀ S, (∫ x, ‖g S x‖ ∂μ) ≤ H * ∑' k, e k := by
    intro S
    apply le_of_tendsto (hcut S)
    filter_upwards [hpeak] with n hn
    exact (R n).upper_test (R n).p (fun x => ‖g S x‖) 0 e hH (R n).hp
      (fun k => ((R n).bin_le_peak k).trans hn) he hs (henv S)
  obtain ⟨seq, hseq⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset ℤ))
  apply MeasureTheory.integrable_of_tendsto (G := fun n => g (seq n))
  · apply ae_of_all
    intro x
    apply (tendsto_const_nhds (x := f x)).congr'
    filter_upwards [hseq.eventually (eventually_ge_atTop ({⌊x⌋} : Finset ℤ))] with n hn
    exact (hag (seq n) x (hn (Finset.mem_singleton_self _))).symm
  · exact fun n => (hgi (seq n)).aestronglyMeasurable
  · apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := H * ∑' k, e k))
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hgi (seq n))]
    exact ENNReal.ofReal_le_ofReal (hmass (seq n))

#print axioms integrable_of_cutoffs

/-- The limiting moment identity. Only convergence against the compact cutoffs
and their absolute values is required of the unknown array. The integrability
of the full test follows in the proof. Use bin_control for the bound hpeak. -/
theorem limiting_integral (R : ℕ → Row) (f : ℝ → ℝ) (μ : Measure ℝ)
    (g : Finset ℤ → ℝ → ℝ) (e : ℤ → ℝ)
    {H L : ℝ} (hH : 0 ≤ H) (hpeak : ∀ᶠ n in atTop, (R n).peak ≤ H)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e)
    (hag : ∀ S x, ⌊x⌋ ∈ S → g S x = f x)
    (hdom : ∀ S x, |f x - g S x| ≤ e ⌊x⌋)
    (hgi : ∀ S, Integrable (g S) μ) (hgm : ∀ S, Measurable (g S))
    (henv : ∀ x, |f x| ≤ e ⌊x⌋)
    (hcutAbs : ∀ S, Tendsto (fun n => (R n).test (R n).p (fun x => ‖g S x‖) 0)
      atTop (𝓝 (∫ x, ‖g S x‖ ∂μ)))
    (hbound : ∀ S x, |g S x| ≤ |f x|)
    (hcut : ∀ S, Tendsto (fun n => (R n).test (R n).p (g S) 0)
      atTop (𝓝 (∫ x, g S x ∂μ)))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hid : ∀ᶠ n in atTop,
      |(R n).test (R n).p f 0 - (R n).test (R n).b f 0| ≤ ε n * ((R n).peak + 1))
    (href : Tendsto (fun n => (R n).test (R n).b f 0) atTop (𝓝 L)) :
    (∫ x, f x ∂μ) = L := by
  have hfi := integrable_of_cutoffs R f μ g e hH hpeak he hs hag
    (fun S x => by simpa only [Real.norm_eq_abs] using (hbound S x).trans (henv x))
    hgi hcutAbs
  apply limiting_identity R f g e (fun S => ∫ x, g S x ∂μ)
    hH hpeak he hs hag hdom hcut _ ε hε hid href
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Eventually.of_forall (fun S => (hgm S).aestronglyMeasurable)
  · exact Eventually.of_forall (fun S => ae_of_all μ
      (fun x => by simpa only [Real.norm_eq_abs] using hbound S x))
  · exact hfi.norm
  · apply ae_of_all
    intro x
    apply (tendsto_const_nhds (x := f x)).congr'
    filter_upwards [eventually_ge_atTop ({⌊x⌋} : Finset ℤ)] with S hS
    exact (hag S x (hS (Finset.mem_singleton_self _))).symm

#print axioms limiting_integral
#print axioms Row.nonneg_bin
#print axioms Row.exists_peak
#print axioms Row.peakIndex_nonneg
#print axioms Row.bin_le_peak
#print axioms Row.peak_nonneg
#print axioms Row.lower_test
#print axioms Row.upper_test
#print axioms bin_control
#print axioms transfer_moment
#print axioms Row.cutoff_error
#print axioms limit_of_cutoffs
#print axioms limiting_identity

end

end TypeII.Transfer
