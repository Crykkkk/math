import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Entropy transfer from contraction of the logarithms of the projections.
The proof iterates a normalized exponential tilt. It avoids differentiation
at zero and does not assume existence of a maximizing density.
-/
noncomputable section
namespace RectangleBath
open Real

structure Law (Ω : Type) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ {f g : Ω → ℝ}, (∀ x, f x ≤ g x) → E f ≤ E g
  strict : ∀ {f : Ω → ℝ}, (∀ x, 0 < f x) → 0 < E f
  one : E (fun _ => 1) = 1

variable {Ω : Type} (μ : Law Ω)
def Pos (f : Ω → ℝ) := ∀ x, 0 < f x
def Dens (f : Ω → ℝ) := Pos f ∧ μ.E f = 1
def H (f : Ω → ℝ) := μ.E (fun x => f x * log (f x))

lemma Law.const (c : ℝ) : μ.E (fun _ => c) = c := by
  have h := μ.E.map_smul c (fun _ => 1)
  simpa [μ.one, Pi.smul_def, smul_eq_mul] using h

lemma Law.scale (c : ℝ) (f : Ω → ℝ) :
    μ.E (fun x => c * f x) = c * μ.E f := by
  simpa [Pi.smul_def, smul_eq_mul] using μ.E.map_smul c f

lemma Law.minus (f g : Ω → ℝ) :
    μ.E (fun x => f x - g x) = μ.E f - μ.E g := μ.E.map_sub f g

lemma kl {f g : Ω → ℝ} (hf : Dens μ f) (hg : Dens μ g) :
    μ.E (fun x => f x * log (g x)) ≤ H μ f := by
  have point (x : Ω) : f x * log (g x) - f x * log (f x) ≤ g x - f x := by
    have hp := hf.1 x
    have h := Real.log_le_sub_one_of_pos (div_pos (hg.1 x) hp)
    rw [Real.log_div (hg.1 x).ne' hp.ne'] at h
    have hh := mul_le_mul_of_nonneg_right h hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hh
    linarith
  have h := μ.mono (f := fun x => f x * log (g x) - f x * log (f x))
    (g := fun x => g x - f x) point
  rw [μ.minus, μ.minus, hf.2, hg.2] at h
  unfold H
  linarith

lemma H_nonneg {f : Ω → ℝ} (hf : Dens μ f) : 0 ≤ H μ f := by
  have h := kl μ hf (g := fun _ => 1) ⟨fun _ => one_pos, μ.one⟩
  simpa [show (fun _ : Ω => (0:ℝ)) = 0 from rfl] using h

structure Scan (ι : Type) where
  P : ι → (Ω → ℝ) → (Ω → ℝ)
  preserves : ∀ i f, Dens μ f → Dens μ (P i f)
  pull : ∀ i f g, Dens μ f → Dens μ g →
    μ.E (fun x => f x * log (P i g x)) = μ.E (fun x => P i f x * log (P i g x))

variable {μ} {ι : Type} [Fintype ι] (S : Scan μ ι)
def Scan.V (f : Ω → ℝ) (x : Ω) : ℝ := ∑ i, log (S.P i f x)
def Scan.score (q : ℝ) (f : Ω → ℝ) : ℝ := ∑ i, H μ (S.P i f) - q * H μ f

lemma Scan.pair {f g : Ω → ℝ} (hf : Dens μ f) (hg : Dens μ g) :
    μ.E (fun x => f x * S.V g x) =
    ∑ i, μ.E (fun x => S.P i f x * log (S.P i g x)) := by
  have he : (fun x => f x * S.V g x) = ∑ i, fun x => f x * log (S.P i g x) := by
    funext x
    simp only [V, Finset.mul_sum, Finset.sum_apply]
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => S.pull i f g hf hg

def Scan.Z (q : ℝ) (f : Ω → ℝ) := μ.E (fun x => exp (S.V f x / q))
def Scan.tilt (q : ℝ) (f : Ω → ℝ) (x : Ω) := exp (S.V f x / q) / S.Z q f

lemma Scan.Zpos (q : ℝ) (f : Ω → ℝ) : 0 < S.Z q f :=
  μ.strict fun _ => Real.exp_pos _

lemma Scan.tilt_dens (q : ℝ) (f : Ω → ℝ) : Dens μ (S.tilt q f) := by
  have hz := S.Zpos q f
  refine ⟨fun x => div_pos (exp_pos _) hz, ?_⟩
  change μ.E (fun x => exp (S.V f x / q) / S.Z q f) = 1
  simp_rw [div_eq_mul_inv, mul_comm _ (S.Z q f)⁻¹]
  rw [μ.scale]
  exact inv_mul_cancel₀ hz.ne'

lemma Scan.tilt_pair {q : ℝ} (hq : 0 < q) {f g : Ω → ℝ} (hg : Dens μ g) :
    μ.E (fun x => g x * S.V f x) - q * μ.E (fun x => g x * log (S.tilt q f x)) =
    q * log (S.Z q f) := by
  have he : (fun x => g x * S.V f x - q * (g x * log (S.tilt q f x))) =
      fun x => (q * log (S.Z q f)) * g x := by
    funext x
    rw [tilt, log_div (Real.exp_pos _).ne' (S.Zpos q f).ne', log_exp]
    field_simp
    ring
  rw [← μ.scale q, ← μ.minus, he, μ.scale, hg.2, mul_one]

theorem Scan.improve {q : ℝ} (hq : 0 < q) {f : Ω → ℝ} (hf : Dens μ f) :
    S.score q f ≤ S.score q (S.tilt q f) := by
  let g := S.tilt q f
  have hg : Dens μ g := S.tilt_dens q f
  have e₁ := S.tilt_pair (f := f) hq hf
  have e₂ := S.tilt_pair (f := f) hq hg
  rw [S.pair hf hf] at e₁
  rw [S.pair hg hf] at e₂
  have p₁ := mul_le_mul_of_nonneg_left (kl μ hf hg) hq.le
  have p₂ : (∑ i, μ.E (fun x => S.P i g x * log (S.P i f x))) ≤ ∑ i, H μ (S.P i g) :=
    Finset.sum_le_sum fun i _ => kl μ (S.preserves i g hg) (S.preserves i f hf)
  change S.score q f ≤ S.score q g
  unfold score
  change (∑ i, H μ (S.P i f)) - q * μ.E (fun x => f x * log (g x)) = _ at e₁
  change _ - q * H μ g = _ at e₂
  linarith

lemma H_cap {f : Ω → ℝ} (hf : Dens μ f) {B : ℝ}
    (hb : ∀ x y, log (f x) - log (f y) ≤ B) : H μ f ≤ B := by
  have h1 := kl μ (f := fun _ => 1) ⟨fun _ => one_pos, μ.one⟩ hf
  simp only [H, one_mul, log_one, μ.const] at h1
  have hp (x : Ω) : log (f x) ≤ B := by
    have hm := μ.mono (f := fun _ => log (f x) - B) (g := fun y => log (f y))
      (fun y => by linarith [hb x y])
    rw [μ.const] at hm
    linarith
  calc
    _ ≤ μ.E (fun x => B * f x) := μ.mono (fun x => by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hp x) (hf.1 x).le)
    _ = B := by rw [μ.scale, hf.2, mul_one]

/-- It suffices that the log oscillations of the conditional expectations
contract after each exponential tilt. No entropy inequality is an input. -/
theorem Scan.factor {q r D : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hr' : r < 1)
    (_hD : 0 ≤ D) (d : ι → Ω → Ω → ℝ) (hd : ∀ i x y, d i x y ≤ D)
    (step : ∀ f : Ω → ℝ, Dens μ f → ∀ L : ℝ, 0 ≤ L →
      (∀ i x y, log (S.P i f x) - log (S.P i f y) ≤ L * d i x y) →
      ∀ i x y, log (S.P i (S.tilt q f) x) - log (S.P i (S.tilt q f) y) ≤ (r*L) * d i x y)
    {f : Ω → ℝ} (hf : Dens μ f) {L : ℝ} (hL : 0 ≤ L)
    (hstart : ∀ i x y, log (S.P i f x) - log (S.P i f y) ≤ L * d i x y) :
    ∑ i, H μ (S.P i f) ≤ q * H μ f := by
  have bound (n : ℕ) : ∀ (u : Ω → ℝ) (_ : Dens μ u) (s : ℝ) (_ : 0 ≤ s)
      (_ : ∀ i x y, log (S.P i u x) - log (S.P i u y) ≤ s * d i x y),
      S.score q u ≤ r^n * ((Fintype.card ι : ℝ) * (s * D)) := by
    induction n with
    | zero =>
      intro u hu s hs h
      have hw : (∑ i, H μ (S.P i u)) ≤ ∑ _ : ι, s*D :=
        Finset.sum_le_sum fun i _ => H_cap (S.preserves i u hu)
          (fun x y => (h i x y).trans (mul_le_mul_of_nonneg_left (hd i x y) hs))
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hw
      unfold score
      rw [pow_zero, one_mul]
      exact (sub_le_self _ (mul_nonneg hq.le (H_nonneg μ hu))).trans hw
    | succ n ih =>
      intro u hu s hs h
      refine (S.improve hq hu).trans ((ih _ (S.tilt_dens q u) _ (mul_nonneg hr hs)
        (step u hu s hs h)).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
  by_contra! hn
  have hp : 0 < S.score q f := sub_pos.mpr hn
  let A := (Fintype.card ι : ℝ) * (L * D)
  have hA : 0 < A := hp.trans_le (by simpa [A] using bound 0 f hf L hL hstart)
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (div_pos hp hA) hr'
  exact (not_lt_of_ge (bound n f hf L hL hstart)) ((lt_div_iff₀ hA).mp h)

end RectangleBath
