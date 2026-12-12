import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular sign for the Type IV transfer

A local holomorphic representative F has d(t) = -t F'(t). The local representative
G on an adjacent chart satisfies G(T(t)) = F(t) + L(t) for a local branch L
whose derivative is 3/(1+3t). Existence of these local charts is an analytic input.
The last theorem uses the induced transfer law on the real axis.
-/

open Filter
open scoped Topology

noncomputable section
namespace TypeIVAngle

def T {𝕜 : Type*} [Field 𝕜] (t : 𝕜) := (1-t)/(1+3*t)

def transfer {𝕜 : Type*} [Field 𝕜] (t d : 𝕜) :=
  3*(1-t)/4 - (1-t)*(1+3*t)/(4*t)*d

theorem t_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {t : 𝕜} (h : 1+3*t ≠ 0) : HasDerivAt T (-4/(1+3*t)^2) t := by
  have hz := hasDerivAt_id' t
  have h1 := hasDerivAt_const t (1 : 𝕜)
  have hh := (h1.sub hz).div (h1.add (hz.const_mul 3)) h
  convert hh using 1
  simp only [Pi.sub_apply, Pi.add_apply]
  congr 1
  ring

/-- Derive the projective gradient transformation by the complex chain rule. -/
theorem derivative_transfer {t : ℂ} (ht : t ≠ 0) (hp : 1+3*t ≠ 0)
    {F G L : ℂ → ℂ} (hF : DifferentiableAt ℂ F t) (hG : DifferentiableAt ℂ G (T t))
    (hL : HasDerivAt L (3/(1+3*t)) t) (hchart : (G ∘ T) =ᶠ[𝓝 t] F + L) :
    -(T t) * deriv G (T t) = transfer t (-t * deriv F t) := by
  have hc := hG.hasDerivAt.comp t (t_deriv hp)
  have he := hc.unique ((hF.hasDerivAt.add hL).congr_of_eventuallyEq hchart)
  have hd : deriv G (T t) = -(deriv F t + 3/(1+3*t))*(1+3*t)^2/4 := by
    rw [← he]
    field_simp
  have hd' : deriv G (T t) = -(deriv F t * (1+3*t) + 3) * (1+3*t)/4 := by
    rw [hd, neg_mul, pow_two, ← mul_assoc, add_mul, div_mul_cancel₀ _ hp]
    ring
  rw [hd']
  unfold transfer T
  calc
    _ = ((1-t)/(1+3*t)*(1+3*t))*(deriv F t*(1+3*t)+3)/4 := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ hp]
      field_simp
      ring

/-- On the upper half of the middle boundary, its image has strictly positive
    imaginary logarithmic derivative. The formula uses Im t = ρ sin θ. -/
theorem angular_im {t : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hu : ρ < 1)
    (ht : 0 < t.im) (hs : Complex.normSq t = ρ^2) :
    (transfer t (↑(3*ρ/(1+3*ρ)) : ℂ)).im = 3*(1-ρ)*t.im/(4*ρ*(1+3*ρ)) ∧
    0 < (transfer t (↑(3*ρ/(1+3*ρ)) : ℂ)).im := by
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at ht
    exact lt_irrefl _ ht
  have he (d : ℝ) : transfer t (d : ℂ) =
      3*(1-t)/4 - (d : ℂ)*(t⁻¹+2-3*t)/4 := by
    unfold transfer
    field_simp
    ring
  suffices hh : (transfer t (↑(3*ρ/(1+3*ρ)) : ℂ)).im = 3*(1-ρ)*t.im/(4*ρ*(1+3*ρ)) by
    refine ⟨hh, ?_⟩
    rw [hh]
    have : 0 < 1-ρ := sub_pos.mpr hu
    positivity
  have aux (d : ℝ) : (transfer t (d : ℂ)).im =
      -3*t.im/4 - d * (-t.im/ρ^2-3*t.im)/4 := by
    rw [he]
    simp [Complex.div_ofNat_im, Complex.mul_im, Complex.inv_im, hs]
  rw [aux]
  field_simp
  ring

/-- With the local phases chosen compatibly, the principal logarithm gives
    the adjacent-boundary sign directly from the two holomorphic charts. -/
theorem adjacent_sign {t : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hu : ρ < 1)
    (ht : 0 < t.im) (hs : Complex.normSq t = ρ^2)
    {F G : ℂ → ℂ} (hF : DifferentiableAt ℂ F t) (hG : DifferentiableAt ℂ G (T t))
    (hd : -t * deriv F t = (↑(3*ρ/(1+3*ρ)) : ℂ))
    (hchart : (G ∘ T) =ᶠ[𝓝 t] F + (fun z => Complex.log ((1+3*z)/2))) :
    0 < (-(T t) * deriv G (T t)).im := by
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, Complex.zero_im] at ht
    exact lt_irrefl _ ht
  have hp : 1 + 3*t ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [Complex.mul_im] at hi
    linarith
  have hm : (1+3*t)/2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp [Complex.div_ofNat_im, Complex.mul_im]
    exact ht.ne'
  have hlin : HasDerivAt (fun z : ℂ => (1+3*z)/2) (3/2) t := by
    simpa only [zero_add, mul_one] using
      (((hasDerivAt_const t (1 : ℂ)).add ((hasDerivAt_id' t).const_mul 3)).div_const 2)
  have hL : HasDerivAt (fun z : ℂ => Complex.log ((1+3*z)/2)) (3/(1+3*t)) t := by
    convert hlin.clog hm using 1
    field_simp
  rw [derivative_transfer ht0 hp hF hG hL hchart, hd]
  exact (angular_im hr hu ht hs).2

/-- At the closest point v the original radial derivative is zero. The transferred
    real derivative at R₀ = T(v) is strictly negative. -/
theorem endpoint_derivative {d : ℝ → ℝ} {v : ℝ} (hv : 0 < v) (hu : v < 1)
    (h0 : HasDerivAt d 0 v) (hd : d v = 3*v/(1+3*v))
    (hR : DifferentiableAt ℝ d (T v))
    (hchart : (d ∘ T) =ᶠ[𝓝 v] (fun t => transfer t (d t))) :
    d (T v) = 0 ∧ HasDerivAt (d ∘ T) (3*(1-v)/(4*v*(1+3*v))) v ∧
    deriv d (T v) < 0 := by
  have hp : 0 < 1+3*v := by positivity
  have hval : d (T v) = 0 := by
    have he : d (T v) = transfer v (d v) := hchart.eq_of_nhds
    rw [he, hd]
    unfold transfer
    field_simp
    ring
  have hcomp : HasDerivAt (d ∘ T) (3*(1-v)/(4*v*(1+3*v))) v := by
    have h1 := hasDerivAt_const v (1 : ℝ)
    have hz := hasDerivAt_id' v
    have ha := h1.sub hz
    have hb := h1.add (hz.const_mul 3)
    have hc := hz.const_mul 4
    have hterm := ((ha.mul hb).div hc (show 4*v ≠ 0 by positivity)).mul h0
    have h := (((ha.const_mul 3).div_const 4).sub hterm).congr_of_eventuallyEq hchart
    convert h using 1
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply, hd]
    field_simp
    ring
  refine ⟨hval, hcomp, ?_⟩
  have hprod := (hR.hasDerivAt.comp v (t_deriv hp.ne')).unique hcomp
  have hs : 0 < 3*(1-v)/(4*v*(1+3*v)) := by
    have : 0 < 1-v := sub_pos.mpr hu
    positivity
  have hn : -4/(1+3*v)^2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  apply lt_of_not_ge
  intro hge
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hge hn.le)) (hprod.symm ▸ hs)

end TypeIVAngle

#print axioms TypeIVAngle.t_deriv
#print axioms TypeIVAngle.derivative_transfer
#print axioms TypeIVAngle.angular_im
#print axioms TypeIVAngle.adjacent_sign
#print axioms TypeIVAngle.endpoint_derivative
