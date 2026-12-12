import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt

/-!
# Binary Type II enumerators, the comparisons in Sections 5, 7 and 8

Indices start at zero, so `node 0` represents the first positive Airy parameter.
The functions `a x`, `d k`, and `u k x` stand for Ai(-x), Ai'(-node k), and
the Airy transform of the k-th Dirichlet mode. All analytic inputs are explicit
hypotheses. In particular this file does not construct the limiting measure,
prove Airy identities, or formalize the transfer from the finite enumerator LP.

The proof uses actual Borel measures on the real line, with no finiteness
assumption on the whole measure or on its atoms. Starting from the cutoff
moment limit, Fatou's lemma excludes mass off the nodes. The norm identities
then force each atom, including its finiteness, and yield equality of measures.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TypeII

variable {μ : Measure ℝ}

/-- Section 7. A positive mass and the limiting Rayleigh quotient of the
cutoffs force the upper bound for the left endpoint of the support. -/
theorem gap_of_cutoff_moments {D energy mass : ℝ} (v : ℕ → ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ, D ≤ x) (hm : 0 < mass)
    (hlim : Tendsto (fun n => ∫ x, (x - D) * (v n x) ^ 2 ∂μ)
      atTop (𝓝 ((energy - D) * mass))) : D ≤ energy := by
  have h : 0 ≤ (energy - D) * mass := by
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    exact mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hm)

/-- Fatou's lemma for a nonnegative sequence with convergent real integrals.
Integrability is essential for the conversion to a lower integral. -/
theorem fatou_of_cutoffs {M : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hp : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hz : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 M)) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal M := by
  have heq : ∀ n, (∫⁻ x, ENNReal.ofReal (f n x) ∂μ) =
      ENNReal.ofReal (∫ x, f n x ∂μ) :=
    fun n => (ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)).symm
  have hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ)
      atTop (𝓝 (ENNReal.ofReal M)) := by
    simp_rw [heq]
    exact ENNReal.tendsto_ofReal hz
  have hfatou := lintegral_liminf_le' (μ := μ)
    (f := fun n x => ENNReal.ofReal (f n x))
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
  have heqp : ∀ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop =
      ENNReal.ofReal (g x) :=
    fun x => (ENNReal.tendsto_ofReal (hp x)).liminf_eq
  simp_rw [heqp, hlim.liminf_eq] at hfatou
  exact hfatou

/-- Fatou's lemma for a nonnegative sequence whose real integrals vanish in
the limit. Integrability is essential for the conversion to a lower integral. -/
theorem ae_nonpos_of_cutoffs {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hg : Measurable g)
    (hp : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hz : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, g x ≤ 0 := by
  have hfatou := fatou_of_cutoffs hi hn hp hz
  rw [ENNReal.ofReal_zero] at hfatou
  have hzero : (fun x => ENNReal.ofReal (g x)) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff hg.ennreal_ofReal).mp (le_antisymm hfatou bot_le)
  filter_upwards [hzero] with x hx
  exact ENNReal.ofReal_eq_zero.mp hx

/-- The lower semicontinuity needed to extend the isometry to a mode. -/
theorem square_limit_le {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {M : ℝ}
    (hu : Measurable u)
    (hp : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (hi : ∀ n, Integrable (fun x => (v n x) ^ 2) μ)
    (hz : Tendsto (fun n => ∫ x, (v n x) ^ 2 ∂μ) atTop (𝓝 M)) :
    Integrable (fun x => (u x) ^ 2) μ ∧ (∫ x, (u x) ^ 2 ∂μ) ≤ M := by
  have hn : ∀ n, 0 ≤ᵐ[μ] (fun x => (v n x) ^ 2) :=
    fun n => ae_of_all μ (fun x => sq_nonneg (v n x))
  have hm : 0 ≤ M := ge_of_tendsto hz
    (Eventually.of_forall (fun n => integral_nonneg_of_ae (hn n)))
  have hgn : 0 ≤ᵐ[μ] (fun x => (u x) ^ 2) := ae_of_all μ (fun x => sq_nonneg (u x))
  have hfatou := fatou_of_cutoffs (g := fun x => (u x) ^ 2)
    hi hn (fun x => (hp x).pow 2) hz
  have hg := (lintegral_ofReal_ne_top_iff_integrable
    (hu.pow_const 2).aestronglyMeasurable hgn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  rw [← ofReal_integral_eq_lintegral_ofReal hg hgn] at hfatou
  exact ⟨hg, (ENNReal.ofReal_le_ofReal_iff hm).mp hfatou⟩

/-- All norms here concern smooth cutoffs or their linear combinations.
In the application J n is the squared norm of 2 g_n - g in the input space.
The two norm limits follow from convergence of g_n in the form norm and
the isometry on smooth compactly supported functions. -/
structure NormCutoffs (μ : Measure ℝ) (u : ℝ → ℝ) (M : ℝ) where
  v : ℕ → ℝ → ℝ
  J : ℕ → ℝ
  measurable : Measurable u
  cutoffMeasurable : ∀ n, Measurable (v n)
  pointwise : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))
  integrable : ∀ n, Integrable (fun x => (v n x) ^ 2) μ
  normLimit : Tendsto (fun n => ∫ x, (v n x) ^ 2 ∂μ) atTop (𝓝 M)
  pairIntegrable : ∀ n m, Integrable (fun x => (2 * v n x - v m x) ^ 2) μ
  pairLimit : ∀ n, Tendsto (fun m => ∫ x, (2 * v n x - v m x) ^ 2 ∂μ) atTop (𝓝 (J n))
  outerLimit : Tendsto J atTop (𝓝 M)

/-- Two applications of Fatou prove exact preservation of the norm.
The second application uses 2 v_n - v_m, so a separate subsequence theorem
for L² convergence is unnecessary. -/
theorem NormCutoffs.norm_eq {u : ℝ → ℝ} {M : ℝ} (C : NormCutoffs μ u M) :
    (∫ x, (u x) ^ 2 ∂μ) = M := by
  obtain ⟨hu, hupper⟩ := square_limit_le C.measurable C.pointwise C.integrable C.normLimit
  have hpair : ∀ n, 2 * (∫ x, (C.v n x) ^ 2 ∂μ) ≤ (∫ x, (u x) ^ 2 ∂μ) + C.J n := by
    intro n
    have hvm : Measurable (C.v n) := C.cutoffMeasurable n
    obtain ⟨hp, hb⟩ := square_limit_le
      (v := fun m x => 2 * C.v n x - C.v m x)
      (u := fun x => 2 * C.v n x - u x)
      ((measurable_const.mul hvm).sub C.measurable)
      (fun x => tendsto_const_nhds.sub (C.pointwise x)) (C.pairIntegrable n) (C.pairLimit n)
    calc
      _ = ∫ x, 2 * (C.v n x) ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, (u x) ^ 2 + (2 * C.v n x - u x) ^ 2 ∂μ := by
        apply integral_mono ((C.integrable n).const_mul 2) (hu.add hp)
        intro x
        change 2 * (C.v n x) ^ 2 ≤ (u x) ^ 2 + (2 * C.v n x - u x) ^ 2
        nlinarith [sq_nonneg (C.v n x - u x)]
      _ = _ := integral_add hu hp
      _ ≤ _ := add_le_add_right hb _
  have hlim : 2 * M ≤ (∫ x, (u x) ^ 2 ∂μ) + M :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul C.normLimit)
      (tendsto_const_nhds.add C.outerLimit) (Eventually.of_forall hpair)
  linarith

/-- Section 8. The vanishing first-mode form and the Wronskian relation
put the measure on the zero set of the Airy factor. -/
theorem ae_zero_of_first_mode {edge d : ℝ} {a u : ℝ → ℝ} (v : ℕ → ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ, edge ≤ x)
    (hd : d ≠ 0) (hw : ∀ x, (edge - x) * u x = a x * d)
    (hu : Measurable u)
    (hp : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (hi : ∀ n, Integrable (fun x => (x - edge) * (v n x) ^ 2) μ)
    (hz : Tendsto (fun n => ∫ x, (x - edge) * (v n x) ^ 2 ∂μ)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, a x = 0 := by
  have hn : ∀ n, 0 ≤ᵐ[μ] (fun x => (x - edge) * (v n x) ^ 2) := by
    intro n
    filter_upwards [hs] with x hx
    exact mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)
  have hg : Measurable (fun x => (x - edge) * (u x) ^ 2) :=
    (measurable_id.sub measurable_const).mul (hu.pow_const 2)
  have hlim := ae_nonpos_of_cutoffs hi hn hg
    (fun x => tendsto_const_nhds.mul ((hp x).pow 2)) hz
  filter_upwards [hs, hlim] with x hx hle
  have hprod : (x - edge) * (u x) ^ 2 = 0 :=
    le_antisymm hle (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _))
  have hwzero : (edge - x) * u x = 0 := by
    rcases mul_eq_zero.mp hprod with hx' | hu'
    · rw [sub_eq_zero.mp hx', sub_self, zero_mul]
    · rw [sq_eq_zero_iff.mp hu', mul_zero]
  exact (mul_eq_zero.mp ((hw x).symm.trans hwzero)).resolve_right hd

/-- Once the Airy factor vanishes almost everywhere, the squared transform
of a single mode is an indicator times a constant. Recover the entire atom. -/
theorem atom_of_mode {node d : ℝ} {a u : ℝ → ℝ}
    (ha : ∀ᵐ x ∂μ, a x = 0)
    (hd : d ≠ 0) (hw : ∀ x, (node - x) * u x = a x * d)
    (hdiag : u node = d ^ 2)
    (hnorm : (∫ x, u x ^ 2 ∂μ) = d ^ 2) :
    μ {node} = ENNReal.ofReal (1 / d ^ 2) := by
  have hind : (fun x => u x ^ 2) =ᵐ[μ]
      ({node} : Set ℝ).indicator (fun _ => (d ^ 2) ^ 2) := by
    filter_upwards [ha] with x hx
    by_cases h : x = node
    · subst x
      simp [hdiag]
    · have hzero : (node - x) * u x = 0 := by rw [hw x, hx, zero_mul]
      have hu : u x = 0 := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm h))
      simp [hu, h]
  have hmass : μ.real {node} * (d ^ 2) ^ 2 = d ^ 2 := by
    have h := (integral_congr_ae hind).symm.trans hnorm
    rw [integral_indicator_const _ (measurableSet_singleton node), smul_eq_mul] at h
    exact h
  have hne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hfinite : μ {node} ≠ ∞ := by
    intro htop
    rw [measureReal_def, htop, ENNReal.toReal_top, zero_mul] at hmass
    exact hne hmass.symm
  have hweight : μ.real {node} = 1 / d ^ 2 := by
    apply (eq_div_iff hne).mpr
    apply mul_right_cancel₀ hne
    rw [mul_assoc, ← sq, one_mul]
    exact hmass
  rw [← hweight, ofReal_measureReal hfinite]

/-- The precise measure conclusion of Section 8 under the limiting test
identities, zero classification, and first-mode cutoff hypotheses. -/
theorem spectral_rigidity
    (node d : ℕ → ℝ) (a : ℝ → ℝ) (u v : ℕ → ℝ → ℝ)
    (hinj : Function.Injective node)
    (hzeros : ∀ x, a x = 0 → x ∈ Set.range node)
    (hd : ∀ k, d k ≠ 0)
    (hw : ∀ k x, (node k - x) * u k x = a x * d k)
    (hdiag : ∀ k, u k (node k) = d k ^ 2)
    (hnorm : ∀ k, (∫ x, (u k x) ^ 2 ∂μ) = d k ^ 2)
    (hs : ∀ᵐ x ∂μ, node 0 ≤ x)
    (hu : Measurable (u 0))
    (hp : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u 0 x)))
    (hi : ∀ n, Integrable (fun x => (x - node 0) * (v n x) ^ 2) μ)
    (hz : Tendsto (fun n => ∫ x, (x - node 0) * (v n x) ^ 2 ∂μ)
      atTop (𝓝 0)) :
    μ = Measure.sum (fun k => ENNReal.ofReal (1 / d k ^ 2) • Measure.dirac (node k)) := by
  have ha := ae_zero_of_first_mode v hs (hd 0) (hw 0) hu hp hi hz
  have hmass : ∀ k, μ {node k} = ENNReal.ofReal (1 / d k ^ 2) :=
    fun k => atom_of_mode ha (hd k) (hw k) (hdiag k) (hnorm k)
  have hmem : ∀ᵐ x ∂μ, x ∈ ⋃ k : ℕ, ({node k} : Set ℝ) := by
    filter_upwards [ha] with x hx
    obtain ⟨k, hk⟩ := hzeros x hx
    exact mem_iUnion.mpr ⟨k, hk.symm⟩
  have hpair : Pairwise (fun k l => Disjoint ({node k} : Set ℝ) {node l}) :=
    fun _ _ hkl => Set.disjoint_singleton.mpr (hinj.ne hkl)
  calc
    μ = μ.restrict (⋃ k : ℕ, ({node k} : Set ℝ)) :=
      (Measure.restrict_eq_self_of_ae_mem hmem).symm
    _ = Measure.sum (fun k => μ.restrict {node k}) :=
      Measure.restrict_iUnion hpair (fun k => measurableSet_singleton (node k))
    _ = _ := by simp_rw [Measure.restrict_singleton, hmass]

/-- A version whose norm hypotheses are solely tests on the smooth cutoff
family. The first mode also carries the vanishing weighted form. -/
theorem spectral_rigidity_of_cutoffs
    (node d : ℕ → ℝ) (a : ℝ → ℝ) (u : ℕ → ℝ → ℝ)
    (hinj : Function.Injective node)
    (hzeros : ∀ x, a x = 0 → x ∈ Set.range node)
    (hd : ∀ k, d k ≠ 0)
    (hw : ∀ k x, (node k - x) * u k x = a x * d k)
    (hdiag : ∀ k, u k (node k) = d k ^ 2)
    (C : ∀ k, NormCutoffs μ (u k) (d k ^ 2))
    (hs : ∀ᵐ x ∂μ, node 0 ≤ x)
    (hi : ∀ n, Integrable (fun x => (x - node 0) * ((C 0).v n x) ^ 2) μ)
    (hz : Tendsto (fun n => ∫ x, (x - node 0) * ((C 0).v n x) ^ 2 ∂μ)
      atTop (𝓝 0)) :
    μ = Measure.sum (fun k => ENNReal.ofReal (1 / d k ^ 2) • Measure.dirac (node k)) :=
  spectral_rigidity node d a u (C 0).v hinj hzeros hd hw hdiag
    (fun k => (C k).norm_eq) hs (C 0).measurable (C 0).pointwise hi hz

/-- Section 5. The rational test lies above its tangent at one.
After clearing the denominator the difference factors as
8 (1 - x)² (17 x + 18). -/
theorem tangent_test {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    17 * x - 16 ≤ x / (9 - 8 * x ^ 2) := by
  have hsq : x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hx.1 hx.2 2
  apply (le_div_iff₀ (by linarith : 0 < 9 - 8 * x ^ 2)).mpr
  have h : 0 ≤ (1 - x) ^ 2 * (17 * x + 18) :=
    mul_nonneg (sq_nonneg _) (by linarith [hx.1])
  nlinarith

/-- The strict comparison needs only the two moments of the law of
(1 - s)/(1 + s) under the probability measure 24 μ. The last term is
the Krasikov–Litsyn bound, with the fourth root written as two square roots. -/
theorem strict_comparison [IsProbabilityMeasure μ] {δ : ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1)
    (hfirst : (∫ x, x ∂μ) = 6 * δ)
    (hsecond : (∫ x, x / (9 - 8 * x ^ 2) ∂μ) = 3 - 3 * Real.sqrt 2 / 2) :
    δ ≤ (1 - (3 * Real.sqrt 2 / 2 - 2) / 17) / 6 ∧
    δ < 331 / 2000 ∧ 1 < 5 * (1 - 2 * δ) ^ 4 ∧
    δ < (1 - 1 / Real.sqrt (Real.sqrt 5)) / 2 := by
  have hu : Integrable (fun x : ℝ => x) μ := by
    apply (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [hs] with x hx
    change ‖x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hq : Integrable (fun x : ℝ => x / (9 - 8 * x ^ 2)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (measurable_id.div (measurable_const.sub
        (measurable_const.mul (measurable_id.pow_const 2)))).aestronglyMeasurable
    filter_upwards [hs] with x hx
    have hsq : x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 2
    have hp : 0 < 9 - 8 * x ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx.1 hp.le)]
    apply (div_le_iff₀ hp).mpr
    linarith [hx.2]
  have hmean : (∫ x, 17 * x - 16 ∂μ) ≤ (∫ x, x / (9 - 8 * x ^ 2) ∂μ) := by
    apply integral_mono_ae ((hu.const_mul 17).sub (integrable_const 16)) hq
    filter_upwards [hs] with x hx
    exact tangent_test hx
  have hc : (∫ _ : ℝ, (16 : ℝ) ∂μ) = 16 := by simp
  rw [integral_sub (hu.const_mul 17) (integrable_const 16),
    integral_const_mul, hfirst, hc, hsecond] at hmean
  have hsqrt : (1414 : ℝ) / 1000 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hδ : δ < 331 / 2000 := by linarith
  have hlower : 669 / 1000 ≤ 1 - 2 * δ := by linarith
  have hpow : 1 < 5 * (1 - 2 * δ) ^ 4 :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 5 * (669 / 1000) ^ 4)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlower 4) (by norm_num))
  have hr : 0 < Real.sqrt (Real.sqrt 5) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hr4 : Real.sqrt (Real.sqrt 5) ^ 4 = 5 := by
    change Real.sqrt (Real.sqrt 5) ^ (2 * 2 : ℕ) = 5
    rw [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  have hroot : 1 / Real.sqrt (Real.sqrt 5) < 1 - 2 * δ := by
    apply (div_lt_iff₀ hr).mpr
    by_contra hn
    have h4 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1 - 2 * δ) hr.le)
      (le_of_not_gt hn) 4
    rw [mul_pow, hr4, one_pow] at h4
    linarith
  exact ⟨by linarith, hδ, hpow, by linarith⟩

#print axioms tangent_test
#print axioms strict_comparison
#print axioms fatou_of_cutoffs
#print axioms square_limit_le
#print axioms NormCutoffs.norm_eq
#print axioms spectral_rigidity_of_cutoffs
#print axioms gap_of_cutoff_moments
#print axioms ae_nonpos_of_cutoffs
#print axioms ae_zero_of_first_mode
#print axioms atom_of_mode
#print axioms spectral_rigidity

end TypeII
