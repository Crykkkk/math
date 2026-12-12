import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type IV boundary separation

The input is a probability measure on [1/2,1] with one exact moment.
For the Green representation this is the image of 6μ by u = (1-s)/(1+s).
The moment condition is equivalent to D(1/3) = 1/4.

The real variable x is cos θ. The final inequality compares squared distances
after clearing the positive squared modulus of the Möbius denominator.
-/

open MeasureTheory

noncomputable section
namespace TypeIVSeparation

abbrev Band := Set.Icc ((1 : ℝ) / 2) 1

def weight (u : ℝ) := (25 + 16 * u) / (25 - 16 * u^2)
def moment (u : Band) := (1 - u.val) * weight u.val
def curvature (u : Band) := u.val * (1 - u.val^2)
def denom (x u : ℝ) := u^2 + (1 - u^2) * x^2
def kernel (x : ℝ) (u : Band) := u.val / denom x u.val

def delta (μ : Measure Band) := (∫ u : Band, u.val ∂μ) / 3
def kappa (μ : Measure Band) := (2 / 3 : ℝ) * ∫ u, curvature u ∂μ
def q (μ : Measure Band) (x : ℝ) := (∫ u, kernel x u ∂μ) / 3
def radius (t : ℝ) := t / (3 * (1 - t))
def adjacent (d : ℝ) := 1 - 4 * d / 3

private lemma band_sq {u : ℝ} (lo : 1/2 ≤ u) (hi : u ≤ 1) :
    1/4 ≤ u^2 ∧ u^2 ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (u - 1/2)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ u + 1) (sub_nonneg.mpr hi)]

private lemma weight_pos {u : ℝ} (lo : 1/2 ≤ u) (hi : u ≤ 1) :
    0 < 25 - 16 * u^2 := by
  linarith [(band_sq lo hi).2]

private lemma weight_bounds {u : ℝ} (lo : 1/2 ≤ u) (hi : u ≤ 1) :
    11/7 ≤ weight u ∧ weight u ≤ 41/9 := by
  have h := weight_pos lo hi
  obtain ⟨hl, hu⟩ := band_sq lo hi
  unfold weight
  constructor
  · rw [le_div_iff₀ h]
    linarith
  · rw [div_le_iff₀ h]
    linarith

/-- The exact tangent certificate for the fourth-degree polynomial. -/
lemma curvature_bound (u : Band) : curvature u ≤ 3/5 * moment u := by
  have lo := u.property.1
  have hi := u.property.2
  have hp : 0 < 25 - 16 * u.val^2 := weight_pos lo hi
  have pos : 0 ≤ u.val := by linarith
  have aux : 0 ≤ 80 * u.val^2 + 200 * u.val + 130 := by positivity
  have poly : 0 ≤ 75 - 77*u.val - 125*u.val^2 + 80*u.val^3 + 80*u.val^4 := by
    nlinarith only [lo, mul_nonneg (sq_nonneg (u.val - 3/4)) aux]
  have h : u.val * (1 + u.val) ≤ 3/5 * weight u.val := by
    unfold weight
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [poly]
  unfold moment curvature
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)]

private lemma denom_pos (x : ℝ) (u : Band) : 0 < denom x u.val := by
  obtain ⟨l,h⟩ := band_sq u.property.1 u.property.2
  unfold denom
  linarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x)]

private lemma int_cont {μ : Measure Band} [IsProbabilityMeasure μ]
    {f : Band → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma int_u (μ : Measure Band) [IsProbabilityMeasure μ] :
    Integrable (fun u : Band => u.val) μ :=
  int_cont continuous_subtype_val

private lemma int_m (μ : Measure Band) [IsProbabilityMeasure μ] : Integrable moment μ := by
  apply int_cont
  unfold moment weight
  apply Continuous.mul
  · fun_prop
  · apply Continuous.div
    · fun_prop
    · fun_prop
    · intro u
      exact (weight_pos u.property.1 u.property.2).ne'

private lemma int_c (μ : Measure Band) [IsProbabilityMeasure μ] : Integrable curvature μ := by
  apply int_cont
  unfold curvature
  fun_prop

private lemma int_k (μ : Measure Band) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (kernel x) μ := by
  apply int_cont
  unfold kernel
  apply Continuous.div
  · exact continuous_subtype_val
  · unfold denom
    fun_prop
  · intro u
    exact (denom_pos x u).ne'

/-- One moment controls both the mean and the curvature. -/
theorem moment_bounds (μ : Measure Band) [IsProbabilityMeasure μ]
    (hm : (∫ u, moment u ∂μ) = 1/4) :
    37/132 ≤ delta μ ∧ delta μ ≤ 155/492 ∧ kappa μ ≤ 1/10 := by
  have hu := int_u μ
  have he := int_m μ
  have hf : Integrable (fun u : Band => 1 - u.val) μ := (integrable_const 1).sub hu
  have hl := integral_mono (hf.const_mul (11/7 : ℝ)) he fun u =>
    mul_comm (11/7 : ℝ) (1-u.val) ▸
      mul_le_mul_of_nonneg_left (weight_bounds u.property.1 u.property.2).1
        (sub_nonneg.mpr u.property.2)
  have hh := integral_mono he (hf.const_mul (41/9 : ℝ)) fun u => by
    change moment u ≤ (41/9 : ℝ) * (1-u.val)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (weight_bounds u.property.1 u.property.2).2
      (sub_nonneg.mpr u.property.2)
  have hc := integral_mono (int_c μ) (he.const_mul (3/5 : ℝ)) curvature_bound
  rw [integral_const_mul, integral_sub (integrable_const _) hu, hm] at hl hh
  rw [integral_const_mul, hm] at hc
  simp only [integral_const, probReal_univ, one_smul] at hl hh
  unfold delta kappa
  exact ⟨by linarith, by linarith, by linarith⟩

theorem strict_rains (μ : Measure Band) [IsProbabilityMeasure μ]
    (hm : (∫ u, moment u ∂μ) = 1/4) :
    delta μ < (3 - Real.sqrt 3) / 4 := by
  have hs : Real.sqrt 3 < 3 - 4*(155/492) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith [(moment_bounds μ hm).2.1]

private lemma kernel_bounds {x : ℝ} (hx : x^2 ≤ 1) (u : Band) :
    u.val ≤ kernel x u ∧ kernel x u ≤ 3 - 2 * u.val ∧
    (kernel x u - u.val) * (1 + 3 * x^2) ≤ 4 * (1 - x^2) * curvature u := by
  have lo := u.property.1
  have hi := u.property.2
  have pos : 0 ≤ u.val := by linarith
  have hl : 0 ≤ 2*u.val - 1 := by linarith
  have hr : 0 ≤ 3 - 2*u.val := by linarith
  obtain ⟨hl2, hu2⟩ := band_sq lo hi
  have hd := denom_pos x u
  have lower : u.val^2 ≤ denom x u.val := by
    unfold denom
    linarith only [mul_nonneg (sub_nonneg.mpr hu2) (sq_nonneg x)]
  have upper : denom x u.val ≤ 1 := by
    unfold denom
    linarith only [mul_nonneg (sub_nonneg.mpr hu2) (sub_nonneg.mpr hx)]
  have sharp : 1 + 3 * x^2 ≤ 4 * denom x u.val := by
    unfold denom
    linarith only [mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hx)]
  have ge : u.val ≤ kernel x u := by
    unfold kernel
    rw [le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left upper pos]
  refine ⟨ge, ?_, ?_⟩
  · unfold kernel
    rw [div_le_iff₀ hd]
    linarith only [mul_nonneg (mul_nonneg pos hl) (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left lower hr]
  · have eqn : (kernel x u - u.val) * denom x u.val = (1 - x^2) * curvature u := by
      unfold kernel
      rw [sub_mul, div_mul_cancel₀ _ hd.ne']
      unfold denom curvature
      ring
    linarith only [eqn, mul_le_mul_of_nonneg_left sharp (sub_nonneg.mpr ge)]

/-- The moment alone also bounds the largest radius, without D(i/√3). -/
theorem angular_bounds (μ : Measure Band) [IsProbabilityMeasure μ]
    (hm : (∫ u, moment u ∂μ) = 1/4) {x : ℝ} (hx : x^2 ≤ 1) :
    delta μ ≤ q μ x ∧ q μ x < 1/2 ∧
    (q μ x - delta μ) * (1 + 3*x^2) ≤ 1/5 * (1 - x^2) := by
  have hu := int_u μ
  have hk := int_k μ x
  have hl := integral_mono hu hk fun u => (kernel_bounds hx u).1
  have hh := integral_mono hk ((integrable_const (3 : ℝ)).sub (hu.const_mul 2))
    fun u => (kernel_bounds hx u).2.1
  have ht := integral_mono ((hk.sub hu).mul_const (1 + 3*x^2))
    ((int_c μ).const_mul (4 * (1-x^2))) fun u => (kernel_bounds hx u).2.2
  simp only [Pi.sub_apply] at hh ht
  rw [integral_sub (integrable_const _) (hu.const_mul _), integral_const_mul] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  rw [integral_mul_const, integral_sub hk hu, integral_const_mul] at ht
  obtain ⟨hd, _, hc⟩ := moment_bounds μ hm
  unfold delta at hd
  unfold kappa at hc
  unfold delta q
  exact ⟨by linarith only [hl], by linarith only [hd, hh],
    by linarith only [ht, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx)]⟩

/-- Rational bounds used by the contour argument. -/
theorem radii {d : ℝ} (dl : 37/132 ≤ d) (dh : d ≤ 155/492) :
    28/100 < d ∧ d < 316/1000 ∧
    129/1000 < radius d ∧ radius d < 154/1000 ∧
    1/3 < adjacent d ∧ adjacent d < 627/1000 := by
  have hp : 0 < 3 * (1 - d) := by linarith
  unfold radius adjacent
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma radial_control {d t x : ℝ}
    (dl : 37/132 ≤ d) (dh : d ≤ 155/492) (dt : d ≤ t) (th : t < 1/2)
    (h : (t-d)*(1+3*x^2) ≤ 1/5*(1-x^2)) :
    radius d ≤ radius t ∧ radius t < 1/3 ∧
    (radius t - radius d) * (48/100 + 224/100*x^2) ≤ 1/10 * (1-x^2) := by
  have ht : 0 < 3*(1-t) := by linarith
  have hd : 0 < 3*(1-d) := by linarith
  have le : radius d ≤ radius t := by
    unfold radius
    rw [div_le_div_iff₀ hd ht]
    linarith
  refine ⟨le, ?_, ?_⟩
  · unfold radius
    rw [div_lt_iff₀ ht]
    linarith
  · have hd1 : d < 316/1000 := (radii dl dh).2.1
    have hm : 0 ≤ 1 + 3*x^2 := by positivity
    have den : 48/100 + 224/100*x^2 ≤ (1-t)*(1+3*x^2) := by
      linarith only [h, mul_le_mul_of_nonneg_right hd1.le hm, sq_nonneg x]
    have hid : (radius t - radius d) * (3*(1-d)) * (1-t) = t - d := by
      have d1 : 0 < 1-d := by linarith
      have t1 : 0 < 1-t := by linarith
      unfold radius
      field_simp
      ring
    have hd2 : (48/100 + 224/100*x^2) * 2 ≤ (3*(1-d))*((1-t)*(1+3*x^2)) := by
      have ms := mul_le_mul_of_nonneg_right (show 2 ≤ 3*(1-d) by linarith)
        (show 0 ≤ (1-t)*(1+3*x^2) from mul_nonneg (by linarith) hm)
      linarith only [ms,den]
    linarith only [h, congrArg (fun z : ℝ => z*(1+3*x^2)) hid,
      mul_le_mul_of_nonneg_left hd2 (sub_nonneg.mpr le)]

private lemma radial_margin {x a v : ℝ} (hlo : -1 ≤ x) (hhi : x < 1)
    (hv : 129/1000 < v) (ha : v ≤ a)
    (hr : (a-v)*(48/100 + 224/100*x^2) ≤ 1/10*(1-x^2)) :
    (a-v) * (x + 29/100) < v * (1-x) := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨hlo, hhi.le⟩
  have hp : 0 < 48/100 + 224/100*x^2 := by positivity
  have poly (y : ℝ) :
      1/10 * (1+y) * (y + 29/100) ≤ 129/1000 * (48/100 + 224/100*y^2) := by
    linarith only [sq_nonneg (18896/100000*y - 129/2000)]
  have hp1 := poly |x|
  rw [sq_abs] at hp1
  have hsub : (a-v)*(|x|+29/100) ≤ 129/1000*(1-|x|) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    have aux := mul_le_mul_of_nonneg_left hp1 (sub_nonneg.mpr habs)
    have heq : (1-|x|)*(1+|x|) = 1-x^2 := by
      nlinarith only [sq_abs x]
    have ah := mul_le_mul_of_nonneg_right hr (show 0 ≤ |x|+29/100 by positivity)
    rw [← heq] at ah
    linarith only [ah, aux]
  have hx := le_abs_self x
  linarith only [hsub, hx, mul_lt_mul_of_pos_right hv (sub_pos.mpr hhi),
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha)]

private lemma real_endpoint {d : ℝ} (dh : d ≤ 155/492) :
    1-2*radius d+(radius d)^2 = (adjacent d)^2*(1+6*radius d+9*(radius d)^2) := by
  have hid : 1-radius d = adjacent d * (1+3*radius d) := by
    have hp : 0 < 1-d := by linarith
    unfold radius adjacent
    field_simp
    ring
  linear_combination (1-radius d + adjacent d*(1+3*radius d)) * hid

/-- The polynomial form of separation is strict at every other angle. -/
theorem separation_algebra {x d t : ℝ} (hlo : -1 ≤ x) (hhi : x < 1)
    (dl : 37/132 ≤ d) (dh : d ≤ 155/492) (dt : d ≤ t) (th : t < 1/2)
    (h : (t-d)*(1+3*x^2) ≤ 1/5*(1-x^2)) :
    (adjacent d)^2*(1+6*radius t*x+9*(radius t)^2) <
    1-2*radius t*x+(radius t)^2 := by
  obtain ⟨_, _, vl, vh, rl, rh⟩ := radii dl dh
  obtain ⟨ha, hb, hr⟩ := radial_control dl dh dt th h
  have hm := radial_margin hlo hhi vl ha hr
  have hs : (adjacent d)^2 ≤ (627/1000 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr rh.le)
      (show 0 ≤ 627/1000 + adjacent d by linarith)]
  have hk : 9*(adjacent d)^2 - 1 ≤ 59/100*(2+6*(adjacent d)^2) := by
    linarith only [hs]
  have hp : 0 < 2+6*(adjacent d)^2 := by positivity
  have coeff : (9*(adjacent d)^2-1)*(radius t+radius d) ≤
      29/100*(2+6*(adjacent d)^2) := by
    have h1 := mul_le_mul_of_nonneg_right hk
      (show 0 ≤ radius t + radius d by linarith)
    have h2 := mul_le_mul_of_nonneg_right
      (show 59/100*(radius t+radius d) ≤ 29/100 by linarith) hp.le
    linarith only [h1, h2]
  linarith only [real_endpoint dh, mul_lt_mul_of_pos_right hm hp,
    mul_le_mul_of_nonneg_left coeff (sub_nonneg.mpr ha)]

/-- Exact squared-distance comparison for the transformed radial boundary. -/
theorem separation (μ : Measure Band) [IsProbabilityMeasure μ]
    (hm : (∫ u, moment u ∂μ) = 1/4) {x : ℝ} (hlo : -1 ≤ x) (hhi : x < 1) :
    (adjacent (delta μ))^2*(1+6*radius (q μ x)*x+9*(radius (q μ x))^2) <
    1-2*radius (q μ x)*x+(radius (q μ x))^2 := by
  have hx : x^2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hhi.le) (show 0 ≤ 1 + x by linarith)]
  obtain ⟨dl, dh, _⟩ := moment_bounds μ hm
  obtain ⟨dt, th, h⟩ := angular_bounds μ hm hx
  exact separation_algebra hlo hhi dl dh dt th h

theorem endpoint (μ : Measure Band) [IsProbabilityMeasure μ]
    (hm : (∫ u, moment u ∂μ) = 1/4) :
    1-2*radius (q μ 1)+(radius (q μ 1))^2 =
    (adjacent (delta μ))^2*(1+6*radius (q μ 1)+9*(radius (q μ 1))^2) := by
  have hk : kernel 1 = fun u : Band => u.val := by
    funext u
    unfold kernel denom
    simp
  have hq : q μ 1 = delta μ := by unfold q delta; rw [hk]
  rw [hq]
  exact real_endpoint (moment_bounds μ hm).2.1

/-- The normal derivative D(1/3) in the variable u. -/
def corner (u : Band) := 3 * u.val / (25 - 16 * u.val^2)

theorem moment_of_corner (μ : Measure Band) [IsProbabilityMeasure μ]
    (hC : (∫ u, corner u ∂μ) = 1/4) : (∫ u, moment u ∂μ) = 1/4 := by
  have hi : Integrable corner μ := by
    apply int_cont
    unfold corner
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro u
      exact (weight_pos u.property.1 u.property.2).ne'
  have hid : moment = fun u => 1 - 3 * corner u := by
    funext u
    have hp := weight_pos u.property.1 u.property.2
    unfold moment weight corner
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne']
    ring
  rw [hid, integral_sub (integrable_const _) (hi.const_mul 3), integral_const_mul, hC]
  simp only [integral_const, probReal_univ, one_smul]
  norm_num

/-- This is |(1-a exp(iθ))/(1+3a exp(iθ))|² for x = cos θ. -/
def mobiusSq (a x : ℝ) := (1 - 2*a*x + a^2) / (1 + 6*a*x + 9*a^2)

/-- Every probability measure with the corner condition has a unique closest direction. -/
theorem nearest (μ : Measure Band) [IsProbabilityMeasure μ]
    (hC : (∫ u, corner u ∂μ) = 1/4) {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    (adjacent (delta μ))^2 ≤ mobiusSq (radius (q μ x)) x ∧
    (mobiusSq (radius (q μ x)) x = (adjacent (delta μ))^2 ↔ x = 1) := by
  have hm := moment_of_corner μ hC
  have hx : x^2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 1+x by linarith)]
  obtain ⟨dl, dh, _⟩ := moment_bounds μ hm
  obtain ⟨dt, th, h⟩ := angular_bounds μ hm hx
  obtain ⟨ha, hb, _⟩ := radial_control dl dh dt th h
  have hp : 0 < radius (q μ x) := by linarith [(radii dl dh).2.2.1]
  have hd : 0 < 1+6*radius (q μ x)*x+9*(radius (q μ x))^2 := by
    linarith only [sq_pos_of_pos (show 0 < 1-3*radius (q μ x) by linarith),
      mul_nonneg hp.le (show 0 ≤ 1+x by linarith)]
  unfold mobiusSq
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hs := (lt_div_iff₀ hd).mpr (separation μ hm hlo hlt)
    exact ⟨hs.le, iff_of_false hs.ne' hlt.ne⟩
  · subst x
    have he := endpoint μ hm
    simp only [mul_one]
    simp only [mul_one] at hd
    have hu := (div_eq_iff hd.ne').mpr he
    exact ⟨hu.ge, iff_of_true hu trivial⟩

/-- The shifted factors are written using reciprocal T to include s = 1/3. -/
def plusShift (s : ℝ) := (1 + 3*s) / (5 * (1-s))
def minusShift (s : ℝ) := (1 - 3*s) / (5 * (1+s))

theorem saddle_factors {s : ℝ} (sl : 129/1000 ≤ s) (sh : s ≤ 627/1000) :
    131/100 < 1 + plusShift s ∧ |1 - plusShift s| < 69/100 ∧
    88/100 < 1 - minusShift s ∧ 1 - minusShift s < 112/100 ∧
    88/100 < 1 + minusShift s ∧ 1 + minusShift s < 112/100 ∧
    0 < (1+s)/(1-s) ∧ (1+s)/(1-s) < 5 := by
  have hp : 0 < 5*(1-s) := by linarith
  have hn : 0 < 5*(1+s) := by linarith
  have h1 : 31/100 < plusShift s := (lt_div_iff₀ hp).mpr (by linarith)
  have h2 : plusShift s < 169/100 := (div_lt_iff₀ hp).mpr (by linarith)
  have h3 : -12/100 < minusShift s := (lt_div_iff₀ hn).mpr (by linarith)
  have h4 : minusShift s < 12/100 := (div_lt_iff₀ hn).mpr (by linarith)
  rw [abs_lt, lt_div_iff₀ (show 0 < 1-s by linarith), div_lt_iff₀ (show 0 < 1-s by linarith)]
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma dominate {a b c d r : ℝ} (hr : r ≤ 5^7)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d)
    (h : 2 * 5^7 * b^80 < c^80) : 2*r*a^80 < d^80 := by
  calc
    2*r*a^80 ≤ 2*5^7*a^80 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by norm_num)) (pow_nonneg ha _)
    _ ≤ 2*5^7*b^80 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (by norm_num)
    _ < c^80 := h
    _ ≤ d^80 := pow_le_pow_left₀ hc hcd _

/-- With k = 40, each selected saddle outweighs twice its opposite, even after
    an arbitrary positive factor bounded by the largest allowed prefactor ratio. -/
theorem saddle_domination {s : ℝ} (sl : 129/1000 ≤ s) (sh : s ≤ 627/1000)
    {j : ℕ} (hj : j ≤ 7) :
    2*((1+s)/(1-s))^j * |1 + minusShift s|^80 < (1 + plusShift s)^80 ∧
    2*((1+s)/(1-s))^j * |1 - plusShift s|^80 < (1 - minusShift s)^80 := by
  obtain ⟨p, m, n, _, b, c, rp, rh⟩ := saddle_factors sl sh
  have hr : ((1+s)/(1-s))^j ≤ 5^7 :=
    (pow_le_pow_left₀ rp.le rh.le j).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hc : |1 + minusShift s| ≤ 112/100 := by
    rw [abs_of_pos (by linarith : 0 < 1 + minusShift s)]
    exact c.le
  constructor
  · exact dominate hr (abs_nonneg _) hc (by norm_num) p.le (by norm_num)
  · exact dominate hr (abs_nonneg _) m.le (by norm_num) n.le (by norm_num)

end TypeIVSeparation

#print axioms TypeIVSeparation.moment_bounds
#print axioms TypeIVSeparation.strict_rains
#print axioms TypeIVSeparation.angular_bounds
#print axioms TypeIVSeparation.separation
#print axioms TypeIVSeparation.endpoint
#print axioms TypeIVSeparation.nearest
#print axioms TypeIVSeparation.saddle_domination
