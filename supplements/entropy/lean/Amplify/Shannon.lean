import Amplify.Base

/-! The inequalities needed to bound information across a finite chain.
They work for any normalized monotone submodular entropy on observations. -/
noncomputable section
namespace Amplify
variable {L : Type} [SemilatticeSup L]
variable {h : L → ℝ} {x y z u v : L} {a b : ℝ}

theorem condH_zero (h : L → ℝ) (e : x ≤ y) : condH h x y = 0 := by
  simp [condH, sup_of_le_right e]

theorem condH_chain (h : L → ℝ) (x y z : L) :
    condH h (x ⊔ y) z = condH h y z + condH h x (y ⊔ z) := by
  unfold condH
  rw [sup_assoc]
  ring

theorem mi_symm (h : L → ℝ) (x y : L) : mi h x y = mi h y x := by
  rw [mi, mi, sup_comm x y, add_comm]

namespace Shannon
variable [OrderBot L] (sh : Shannon h)
include sh

theorem nn (x : L) : 0 ≤ h x := sh.empty ▸ sh.mono (bot_le : ⊥ ≤ x)

theorem condH_nonneg (x y : L) : 0 ≤ condH h x y :=
  sub_nonneg.mpr (sh.mono le_sup_right)

theorem subadd (x y : L) : h (x ⊔ y) ≤ h x + h y := by
  simpa [sh.empty] using sh.submod x y ⊥

theorem mi_nonneg (x y : L) : 0 ≤ mi h x y :=
  sub_nonneg.mpr (sh.subadd x y)

theorem cond_le (x y : L) : condH h x y ≤ h x :=
  sub_le_iff_le_add.mpr (sh.subadd x y)

theorem cincr (e : x ≤ y) (z : L) : condH h x z ≤ condH h y z :=
  sub_le_sub (sh.mono (sup_le_sup e (le_refl z))) le_rfl

theorem cdecr (e : x ≤ y) (z : L) : condH h z y ≤ condH h z x := by
  have t := sh.submod z y x
  rw [sup_assoc, sup_of_le_left e] at t
  unfold condH
  linarith

theorem charge (xy : condH h x y ≤ a) (e : y ≤ z) : condH h x z ≤ a :=
  (sh.cdecr e x).trans xy

theorem csub (x y z : L) : condH h (x ⊔ y) z ≤ condH h x z + condH h y z := by
  unfold condH
  linarith [sh.submod x y z]

theorem combine (hx : condH h x z ≤ a) (hy : condH h y z ≤ b) :
    condH h (x ⊔ y) z ≤ a+b :=
  (sh.csub x y z).trans (add_le_add hx hy)

theorem via (x y z : L) :
    condH h x z ≤ condH h y z + condH h x (y ⊔ z) := by
  rw [← condH_chain]
  exact sh.cincr le_sup_left z

theorem triangle (x y z : L) : condH h x z ≤ condH h y z + condH h x y :=
  (sh.via x y z).trans (add_le_add le_rfl (sh.cdecr le_sup_left _))

theorem mi_mono_left (e : x ≤ y) (z : L) : mi h x z ≤ mi h y z := by
  have t := sh.cdecr e z
  unfold condH at t
  rw [sup_comm z x, sup_comm z y] at t
  unfold mi
  linarith

theorem mi_mono (e : x ≤ u) (f : y ≤ v) : mi h x y ≤ mi h u v := by
  refine (sh.mi_mono_left e _).trans ?_
  rw [mi_symm h u y, mi_symm h u v]
  exact sh.mi_mono_left f _

theorem mi_grow (x y u v : L) :
    mi h (x ⊔ u) (y ⊔ v) ≤ mi h x y + condH h u x + condH h v y := by
  have w := sh.mono (sup_le_sup (le_sup_left : x ≤ x ⊔ u) (le_sup_left : y ≤ y ⊔ v))
  unfold mi condH
  rw [sup_comm u x, sup_comm v y]
  linarith

theorem two_sources (x y u v : L) :
    condH h x u + condH h y v ≤
      condH h (x ⊔ y) (u ⊔ v) + mi h (x ⊔ u) (y ⊔ v) := by
  unfold condH mi
  rw [sup_sup_sup_comm x y u v]
  linarith [sh.subadd u v]

theorem mask_cost (e : x ≤ y) (g u : L) :
    condH h x u ≤ condH h x (u ⊔ g) + mi h g y + condH h u y := by
  have l := sh.mi_mono (le_refl g) (sup_le_sup e (le_refl u))
  have r := sh.mono (show g ⊔ y ≤ g ⊔ (y ⊔ u) from sup_le_sup le_rfl le_sup_left)
  have w := sh.subadd u g
  unfold condH mi at *
  rw [sup_comm g (x ⊔ u), sup_assoc x u g] at l
  rw [sup_comm u y]
  linarith

theorem transmit (x y e f g : L) :
    condH h x (e ⊔ g) ≤ condH h y f + condH h f (e ⊔ g) +
      condH h x (e ⊔ g ⊔ y) := by
  have t := sh.via x y (e ⊔ g)
  rw [sup_comm y (e ⊔ g)] at t
  linarith [sh.triangle y f (e ⊔ g)]

end Shannon
end Amplify
