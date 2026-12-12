import Amplify.Amplification
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Rank is a Shannon valuation. To add a fresh copy of V to W along U,
embed x as (f x, x mod U) and the old space by y ↦ (y,0). -/
noncomputable section
namespace Amplify.Rank
open Module Submodule
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def H (a : Submodule K V) : ℝ := finrank K a

theorem modular [FiniteDimensional K V] (a b : Submodule K V) :
    H (a ⊔ b) + H (a ⊓ b) = H a + H b := by
  unfold H
  exact_mod_cast a.finrank_sup_add_finrank_inf_eq b

theorem shannon [FiniteDimensional K V] : Shannon (H (K:=K) (V:=V)) where
  empty := by simp [H]
  mono := fun _ _ h => Nat.cast_le.mpr (Submodule.finrank_mono h)
  submod a b c := by
    have h := modular (a ⊔ c) (b ⊔ c)
    rw [← sup_sup_sup_comm, sup_idem] at h
    rw [← h]
    exact add_le_add le_rfl (Nat.cast_le.mpr (Submodule.finrank_mono
      (le_inf le_sup_right le_sup_right)))

def pull (f : V →ₗ[K] W) (a : Submodule K V) := a.map f

@[simp] theorem pull_sup (f : V →ₗ[K] W) (a b : Submodule K V) :
    pull f (a ⊔ b) = pull f a ⊔ pull f b := map_sup _ _ _

@[simp] theorem pull_bot (f : V →ₗ[K] W) :
    pull f ⊥ = ⊥ := map_bot _

theorem preserve {f : V →ₗ[K] W} (hf : Function.Injective f) (a : Submodule K V) :
    H (pull f a) = H a := by
  unfold H pull
  rw [(a.equivMapOfInjective f hf).finrank_eq]

variable (u : Submodule K V) (f : V →ₗ[K] W)
abbrev old := LinearMap.inl K W (V ⧸ u)
abbrev fresh := f.prod u.mkQ

theorem old_inj : Function.Injective (old (W:=W) u) :=
  fun _ _ h => congrArg Prod.fst h

theorem fresh_inj (hf : Function.Injective f) : Function.Injective (fresh u f) :=
  fun _ _ h => hf (congrArg Prod.fst h)

theorem match_sub {a : Submodule K V} (ha : a ≤ u) :
    pull (fresh u f) a = pull (old u) (pull f a) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨f x, ⟨x,hx,rfl⟩, Prod.ext rfl ?_⟩
    exact ((Submodule.Quotient.mk_eq_zero u).mpr (ha hx)).symm
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,Prod.ext rfl ((Submodule.Quotient.mk_eq_zero u).mpr (ha hx))⟩

theorem intersection (a : Submodule K W) (ha : pull f u ≤ a) (b : Submodule K V) :
    pull (old u) a ⊓ pull (fresh u f) b = pull (fresh u f) (u ⊓ b) := by
  apply le_antisymm
  · rintro _ ⟨⟨y,_,hy⟩,⟨x,hx,rfl⟩⟩
    have h : u.mkQ x = 0 := (congrArg Prod.snd hy).symm
    exact ⟨x,⟨(Quotient.mk_eq_zero u).mp h,hx⟩,rfl⟩
  · have h : pull (fresh u f) u ≤ pull (old u) a := by
      rw [match_sub u f le_rfl]
      exact map_mono ha
    exact le_inf ((map_mono inf_le_left).trans h) (map_mono inf_le_right)

theorem joint [FiniteDimensional K V] [FiniteDimensional K W]
    (hf : Function.Injective f) (a : Submodule K W) (ha : pull f u ≤ a)
    (b : Submodule K V) :
    H (pull (old u) a ⊔ pull (fresh u f) b) =
      H a + (H (u ⊔ b) - H u) := by
  have h := modular (pull (old u) a) (pull (fresh u f) b)
  rw [intersection u f a ha, preserve (old_inj (W:=W) u), preserve (fresh_inj u f hf),
    preserve (fresh_inj u f hf)] at h
  linarith only [h,modular u b]

end Amplify.Rank
