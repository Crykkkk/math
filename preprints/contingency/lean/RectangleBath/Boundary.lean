import RectangleBath.TwoRows
import RectangleBath.ThreeRows
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Homogeneity and closure at the boundary of the positive cone. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace RectangleBath
variable {Ω I ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq I]

def Ent (f : Ω → ℝ) := H (uniform Ω) f -
  (uniform Ω).E f * log ((uniform Ω).E f)

lemma Ent.dens {f : Ω → ℝ} (h : Dens (uniform Ω) f) : Ent f = H (uniform Ω) f := by
  simp [Ent,h.2]

lemma Ent.scale {f : Ω → ℝ} (hf : Pos f) {a : ℝ} (ha : 0 < a) :
    Ent (fun x => a * f x) = a * Ent f := by
  let μ := uniform Ω
  have he : (fun x => a * f x * log (a * f x)) =
      (a * log a) • f + a • (fun x => f x * log (f x)) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, log_mul ha.ne' (hf x).ne']
    ring
  unfold Ent H
  rw [he, map_add, map_smul, map_smul, Law.scale, log_mul ha.ne' (μ.strict hf).ne']
  simp only [smul_eq_mul]
  ring

lemma Ent.cont {F : ℝ → Ω → ℝ} (hF : ∀ x, Continuous (fun t => F t x)) :
    Continuous (fun t => Ent (F t)) := by
  have he : Continuous (fun t => (uniform Ω).E (F t)) := by
    change Continuous (fun t => (∑ x, F t x) / (Fintype.card Ω : ℝ))
    exact (continuous_finset_sum _ fun x _ => hF x).div_const _
  refine Continuous.sub ?_ (continuous_mul_log.comp he)
  change Continuous (fun t => (∑ x, F t x * log (F t x)) / (Fintype.card Ω : ℝ))
  exact (continuous_finset_sum _ fun x _ => continuous_mul_log.comp (hF x)).div_const _

theorem extend_factor (O : ι → Ω → I) (k : ℝ)
    (h : ∀ f, Dens (uniform Ω) f →
      k * H (uniform Ω) f ≤ ∑ i, (H (uniform Ω) f - H (uniform Ω) (cond (O i) f)))
    {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    k * Ent f ≤ ∑ i, (Ent f - Ent (cond (O i) f)) := by
  have interior (g : Ω → ℝ) (hg : Pos g) :
      k * Ent g ≤ ∑ i, (Ent g - Ent (cond (O i) g)) := by
    let a := ((uniform Ω).E g)⁻¹
    have ha : 0 < a := inv_pos.mpr ((uniform Ω).strict hg)
    let v := fun x => a * g x
    have hv : Dens (uniform Ω) v := ⟨fun x => mul_pos ha (hg x), by
      unfold v; rw [Law.scale]; exact inv_mul_cancel₀ ((uniform Ω).strict hg).ne'⟩
    have h0 := h v hv
    have h1 : H (uniform Ω) v = a * Ent g := (Ent.dens hv).symm.trans (Ent.scale hg ha)
    have h2 (i : ι) : H (uniform Ω) (cond (O i) v) = a * Ent (cond (O i) g) := by
      rw [← Ent.dens (cond_preserves _ _ hv)]
      have e : cond (O i) v = fun x => a * cond (O i) g x := funext (cond_scale _ _ _)
      rw [e, Ent.scale (cond_pos _ hg) ha]
    simp_rw [h1,h2,← mul_sub,← Finset.mul_sum] at h0
    rw [mul_left_comm] at h0
    exact le_of_mul_le_mul_left h0 ha
  let F := fun (t : ℝ) (x : Ω) => f x + t
  have hc : Continuous (fun t => Ent (F t)) := Ent.cont fun _ => continuous_const.add continuous_id
  have hd (i : ι) : Continuous (fun t => Ent (cond (O i) (F t))) := by
    apply Ent.cont
    intro x
    unfold cond F
    exact (continuous_finset_sum _ fun _ _ => continuous_const.add continuous_id).div_const _
  have hL := (continuous_const.mul hc : Continuous (fun t => k * Ent (F t)))
  have hR : Continuous (fun t => ∑ i, (Ent (F t) - Ent (cond (O i) (F t)))) :=
    continuous_finset_sum _ fun i _ => hc.sub (hd i)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), k * Ent (F t) ≤
      ∑ i, (Ent (F t) - Ent (cond (O i) (F t))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact interior _ fun x => add_pos_of_nonneg_of_pos (hf x) ht
  have h0 := le_of_tendsto_of_tendsto
    (hL.continuousAt.continuousWithinAt.tendsto) (hR.continuousAt.continuousWithinAt.tendsto) he
  simpa only [F,add_zero] using h0

/-- Uniform two-row entropy factorization, including zero densities. -/
theorem two_rows {n : ℕ} {c : Fin n → ℕ} {r : ℕ} [Nonempty (Two.Table c r)] (hn : 2 ≤ n)
    {f : Two.Table c r → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Ent f ≤ ∑ p : Two.Pair n, (Ent f - Ent (cond (Two.seen p) f)) := by
  simpa only [one_mul] using
    extend_factor Two.seen 1 (fun _ hg => by rw [one_mul]; exact Two.factor hn hg) hf

theorem three_rows_boundary (O : R → Ω → I) (d : R → Ω → Ω → ℕ)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hzero : ∀ i x y, d i x y = 0 → O i x = O i y)
    (hcomp : Comparison O d c) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    c/6 * Ent f ≤ ∑ i, (Ent f - Ent (cond (O i) f)) :=
  extend_factor O _ (fun _ hg => three_rows O d hc hc' hzero hcomp hg) hf
end RectangleBath
