import Mathlib.Data.Setoid.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Common interface for finite experiments. A finer observation is larger,
so joint observation is lattice supremum. A law may have null outcomes. -/
noncomputable section
namespace Amplify
open Classical
abbrev Obs (Ω : Type) := OrderDual (Setoid Ω)

namespace Obs
variable {Ω Γ α : Type}

def rel (a : Obs Ω) (x y : Ω) : Prop := (OrderDual.ofDual a).r x y

def read (f : Ω → α) : Obs Ω := OrderDual.toDual (Setoid.ker f)

def pull (f : Γ → Ω) (a : Obs Ω) : Obs Γ :=
  OrderDual.toDual (Setoid.comap f (OrderDual.ofDual a))

@[simp] theorem rel_read (f : Ω → α) (x y : Ω) :
    rel (read f) x y ↔ f x = f y := Iff.rfl

@[simp] theorem rel_pull (f : Γ → Ω) (a : Obs Ω) (x y : Γ) :
    rel (pull f a) x y ↔ rel a (f x) (f y) := Iff.rfl

@[simp] theorem rel_sup (a b : Obs Ω) (x y : Ω) :
    rel (a ⊔ b) x y ↔ rel a x y ∧ rel b x y := Iff.rfl

@[simp] theorem rel_bot (x y : Ω) : rel ⊥ x y ↔ True := Iff.rfl

theorem le_def {a b : Obs Ω} :
    a ≤ b ↔ ∀ ⦃x y⦄, rel b x y → rel a x y := Iff.rfl

theorem ext {a b : Obs Ω} (e : ∀ x y, rel a x y ↔ rel b x y) : a = b :=
  Setoid.ext e

@[simp] theorem pull_sup (f : Γ → Ω) (a b : Obs Ω) :
    pull f (a ⊔ b) = pull f a ⊔ pull f b := by
  apply ext; intro x y; simp

@[simp] theorem pull_bot (f : Γ → Ω) :
    pull f ⊥ = ⊥ := by
  apply ext; intro x y; simp
end Obs

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
variable {Ω : Type} [Fintype Ω]
def mass (μ : Law Ω) (a : Obs Ω) (x : Ω) :=
  ∑ y, if Obs.rel a x y then μ.w y else 0

def H (μ : Law Ω) (a : Obs Ω) :=
  ∑ x, μ.w x * (-Real.log (μ.mass a x))

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]
end Law

variable {L : Type} [SemilatticeSup L] [OrderBot L]
structure Shannon (h : L → ℝ) : Prop where
  empty : h ⊥ = 0
  mono : Monotone h
  submod : ∀ x y z, h (x ⊔ y ⊔ z) + h z ≤ h (x ⊔ z) + h (y ⊔ z)

def condH (h : L → ℝ) (a b : L) : ℝ := h (a ⊔ b) - h b
def mi (h : L → ℝ) (a b : L) : ℝ := h a + h b - h (a ⊔ b)

end Amplify
