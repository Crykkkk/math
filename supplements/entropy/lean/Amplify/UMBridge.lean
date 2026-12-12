import Amplify.RankView
import Amplify.ModelView
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-! Binary row spaces as finite linear observations, with joint values in nats. -/
noncomputable section
namespace Amplify.BinaryRow
open Classical Module Rank.Tree
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def obs (a : Row K V) : Obs V := Obs.read a.dualCoannihilator.mkQ

@[simp] theorem rel_obs (a : Row K V) (x y : V) : Obs.rel (obs a) x y ↔ rel a x y := by
  rw [obs, Obs.rel_read, ← sub_eq_zero, ← map_sub, rel]
  exact Submodule.Quotient.mk_eq_zero _

theorem obs_sup (a b : Row K V) : obs (a ⊔ b) = obs a ⊔ obs b := by
  apply Obs.ext; intro x y; simp

@[simp] theorem obs_bot [FiniteDimensional K V] : obs (⊥ : Row K V) = ⊥ := by
  apply Obs.ext; intro x y; simp [rel]

theorem obs_stable (a : Row K V) : Model.Stable (obs a) := by
  intro x y d
  simp only [rel_obs, rel, add_sub_add_right_eq_sub]

theorem obs_join [FiniteDimensional K V] {I : Type} (s : Finset I) (f : I → Row K V) :
    obs (s.sup f) = s.sup (obs ∘ f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sup_insert, Finset.sup_insert, obs_sup, ih]; rfl


variable [Fintype K] [Fintype V] [FiniteDimensional K V]

def fiber (a : Row K V) (x : V) : {y : V // Obs.rel (obs a) x y} ≃ a.dualCoannihilator where
  toFun y := ⟨x-y.val, (rel_obs _ _ _).mp y.property⟩
  invFun d := ⟨x-d.val, (rel_obs _ _ _).mpr (by simpa only [rel, sub_sub_cancel] using d.property)⟩
  left_inv y := Subtype.ext (sub_sub_cancel _ _)
  right_inv d := Subtype.ext (sub_sub_cancel _ _)

theorem mass_obs (a : Row K V) (x : V) :
    (Law.uniform V).mass (obs a) x = ((Fintype.card K : ℝ) ^ (finrank K a))⁻¹ := by
  letI : Fintype a.dualCoannihilator := Fintype.ofFinite _
  have eq := Fintype.card_congr (fiber a x)
  rw [Fintype.card_subtype, Module.card_eq_pow_finrank (K:=K)] at eq
  rw [Law.mass, ← Finset.sum_filter, Law.uniform, Finset.sum_const, nsmul_eq_mul, eq]
  change ((↑(Fintype.card K ^ finrank K a.dualCoannihilator) : ℝ) *
    (Fintype.card V : ℝ)⁻¹) = _
  rw [Module.card_eq_pow_finrank (K:=K) (V:=V),
    ← Subspace.finrank_add_finrank_dualCoannihilator_eq a, pow_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem H_obs (a : Row K V) :
    (Law.uniform V).H (obs a) = Rank.H a * Real.log (Fintype.card K) := by
  rw [Law.H]
  simp only [mass_obs, Real.log_inv, neg_neg, Real.log_pow, ← Finset.sum_mul,
    Law.total, one_mul, Rank.H]

theorem profile {I : Type} (s : Finset I) (f : I → Row K V) :
    (Law.uniform V).H (s.sup (obs ∘ f)) = Rank.H (s.sup f) * Real.log (Fintype.card K) := by
  rw [← obs_join, H_obs]

theorem binary {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    [FiniteDimensional (ZMod 2) W] {I : Type} (s : Finset I) (f : I → Row (ZMod 2) W) :
    (Law.uniform W).H (s.sup (obs ∘ f)) = Rank.H (s.sup f) * Real.log 2 := by
  rw [profile, ZMod.card, Nat.cast_ofNat]

end Amplify.BinaryRow
