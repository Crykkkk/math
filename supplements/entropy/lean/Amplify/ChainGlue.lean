import Amplify.Base

/-! Join a finite past to a fresh edge, conditionally independently over their common
packet. Null pairs use a corrected new edge so the two observations agree everywhere. -/
noncomputable section
namespace Amplify.ChainGlue
open Classical

variable {Ω Γ Ξ : Type}
variable [Fintype Ω] [Fintype Γ] [Fintype Ξ]

def Pres (ν : Law Γ) (μ : Law Ω) (f : Γ → Ω) : Prop :=
  ∀ g : Ω → ℝ, ∑ x, ν.w x * g (f x) = ∑ y, μ.w y * g y

theorem Pres.comp {ν : Law Γ} {μ : Law Ω} {ρ : Law Ξ}
    {f : Γ → Ω} {g : Ξ → Γ} (hf : Pres ν μ f) (hg : Pres ρ ν g) :
    Pres ρ μ (f ∘ g) := by
  intro a
  exact (hg (a ∘ f)).trans (hf a)

omit [Fintype Ω] in
theorem refl (a : Obs Ω) (x : Ω) : Obs.rel a x x :=
  (OrderDual.ofDual a).refl' x

omit [Fintype Ω] in
theorem symm {a : Obs Ω} {x y : Ω} (e : Obs.rel a x y) : Obs.rel a y x :=
  (OrderDual.ofDual a).symm' e

omit [Fintype Ω] in
theorem trans {a : Obs Ω} {x y z : Ω} (e : Obs.rel a x y) (d : Obs.rel a y z) :
    Obs.rel a x z := (OrderDual.ofDual a).trans' e d

omit [Fintype Ω] in
theorem class_eq {a : Obs Ω} {x y : Ω} (e : Obs.rel a x y) (t : Ω) :
    Obs.rel a x t ↔ Obs.rel a y t :=
  ⟨trans (symm e),trans e⟩

theorem same_mass (μ : Law Ω) {a : Obs Ω} {x y : Ω} (e : Obs.rel a x y) :
    μ.mass a x = μ.mass a y := by
  apply Finset.sum_congr rfl
  intro t _
  exact if_congr (class_eq e t) rfl rfl

theorem mass_ge (μ : Law Ω) (a : Obs Ω) (x : Ω) : μ.w x ≤ μ.mass a x := by
  let f := fun t => if Obs.rel a x t then μ.w t else 0
  have h : ∀ t ∈ Finset.univ, 0 ≤ f t := by
    intro t _
    dsimp [f]
    split
    · exact μ.nonneg _
    · exact le_rfl
  have e : f x = μ.w x := if_pos (refl a x)
  exact e.ge.trans (Finset.single_le_sum h (Finset.mem_univ x))

theorem mass_pos (μ : Law Ω) (a : Obs Ω) (x : Ω) (hx : μ.w x ≠ 0) :
    0 < μ.mass a x :=
  lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx)) (mass_ge μ a x)

theorem Pres.mass {ν : Law Γ} {μ : Law Ω} {f : Γ → Ω} (hf : Pres ν μ f)
    (a : Obs Ω) (x : Ω) :
    (∑ t, if Obs.rel a x (f t) then ν.w t else 0) = μ.mass a x := by
  simpa [Law.mass, mul_ite] using hf (fun y => if Obs.rel a x y then 1 else 0)

theorem Pres.H {ν : Law Γ} {μ : Law Ω} {f : Γ → Ω} (hf : Pres ν μ f)
    (a : Obs Ω) : ν.H (Obs.pull f a) = μ.H a := by
  have hm : ∀ x, ν.mass (Obs.pull f a) x = μ.mass a (f x) := fun x => hf.mass a (f x)
  simp only [Law.H,hm]
  exact hf (fun x => -Real.log (μ.mass a x))

theorem Pres.nonnull {ν : Law Γ} {μ : Law Ω} {f : Γ → Ω} (hf : Pres ν μ f)
    {x : Γ} (hx : ν.w x ≠ 0) : μ.w (f x) ≠ 0 := by
  have he : ν.w x ≤ μ.w (f x) := by
    have heq : μ.mass (Obs.read id) (f x) = μ.w (f x) := by
      simp [Law.mass]
    rw [← heq, ← hf.mass]
    exact mass_ge ν (Obs.pull f (Obs.read id)) x
  exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (ν.nonneg _) (Ne.symm hx)) he)

variable (ν : Law Γ) (μ : Law Ω) (f : Γ → Ω) (u : Obs Ω)

def wt (p : Γ × Ω) : ℝ :=
  if Obs.rel u (f p.1) p.2 then ν.w p.1 * (μ.mass u (f p.1))⁻¹ * μ.w p.2 else 0

def newEdge (p : Γ × Ω) : Ω :=
  if Obs.rel u (f p.1) p.2 then p.2 else f p.1

omit [Fintype Ω] [Fintype Γ] in
theorem agrees (p : Γ × Ω) : Obs.rel u (f p.1) (newEdge f u p) := by
  unfold newEdge
  split
  · assumption
  · exact refl _ _

omit [Fintype Ω] [Fintype Γ] in
theorem align :
    Obs.pull (fun p : Γ × Ω => f p.1) u = Obs.pull (newEdge f u) u := by
  apply Obs.ext
  intro p q
  simp only [Obs.rel_pull]
  exact ⟨fun e => trans (trans (symm (agrees f u p)) e) (agrees f u q),
    fun e => trans (trans (agrees f u p) e) (symm (agrees f u q))⟩

variable {ν μ f}

theorem row (hf : Pres ν μ f) (x : Γ) : (∑ y, wt ν μ f u (x,y)) = ν.w x := by
  calc
    _ = (ν.w x * (μ.mass u (f x))⁻¹) * μ.mass u (f x) := by
      conv_rhs => arg 2; unfold Law.mass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp [wt,mul_ite]
    _ = _ := by
      by_cases hx : ν.w x = 0
      · simp [hx]
      · rw [mul_assoc, inv_mul_cancel₀ (mass_pos μ u (f x) (hf.nonnull hx)).ne', mul_one]

theorem col (hf : Pres ν μ f) (y : Ω) : (∑ x, wt ν μ f u (x,y)) = μ.w y := by
  calc
    _ = (∑ x, if Obs.rel u y (f x) then ν.w x else 0) * (μ.mass u y)⁻¹ * μ.w y := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases e : Obs.rel u (f x) y
      · simp [wt,e,symm e,same_mass μ e]
      · have e' : ¬Obs.rel u y (f x) := fun h => e (symm h)
        simp [wt,e,e']
    _ = _ := by
      rw [hf.mass]
      by_cases hy : μ.w y = 0
      · simp [hy]
      · rw [mul_inv_cancel₀ (mass_pos μ u y hy).ne',one_mul]

def glue (hf : Pres ν μ f) : Law (Γ × Ω) where
  w := wt ν μ f u
  nonneg p := by
    unfold wt
    split
    · exact mul_nonneg
        (mul_nonneg (ν.nonneg _) (inv_nonneg.mpr ((μ.nonneg _).trans (mass_ge μ u _))))
        (μ.nonneg _)
    · exact le_rfl
  total := by
    rw [Fintype.sum_prod_type]
    simp only [row u hf,ν.total]

theorem old_pres (hf : Pres ν μ f) : Pres (glue u hf) ν Prod.fst := by
  intro a
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [glue,← Finset.sum_mul, row u hf]

theorem new_pres (hf : Pres ν μ f) : Pres (glue u hf) μ (newEdge f u) := by
  intro a
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x, wt ν μ f u (x,y) * a y := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases e : Obs.rel u (f x) y <;> simp [glue,wt,newEdge,e]
    _ = _ := by rw [← Finset.sum_mul,col u hf]


theorem joint_mass (hf : Pres ν μ f) (a : Obs Γ) (ha : Obs.pull f u ≤ a)
    (b : Obs Ω) (p : Γ × Ω) :
    (glue u hf).mass (Obs.pull Prod.fst a ⊔ Obs.pull (newEdge f u) b) p =
      ν.mass a p.1 * ((μ.mass u (newEdge f u p))⁻¹ * μ.mass (u ⊔ b) (newEdge f u p)) := by
  unfold Law.mass
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Obs.rel_sup, Obs.rel_pull]
  by_cases e : Obs.rel a p.1 x
  · have er : Obs.rel u (f p.1) (f x) := Obs.le_def.mp ha e
    have et : Obs.rel u (newEdge f u p) (f x) := trans (symm (agrees f u p)) er
    simp only [e, true_and, if_true]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : Obs.rel u (f x) y
    · have e' := trans et h
      have em := same_mass μ et
      unfold Law.mass at em
      have hg : newEdge f u (x,y) = y := if_pos h
      simp [glue,wt,h,hg,em,e',mul_assoc,mul_ite,Law.mass]
    · have e' : ¬Obs.rel u (newEdge f u p) y := fun eh => h (trans (symm et) eh)
      simp [glue,wt,h,e']
  · simp [e]

theorem joint_H (hf : Pres ν μ f) (a : Obs Γ) (ha : Obs.pull f u ≤ a)
    (b : Obs Ω) :
    (glue u hf).H (Obs.pull Prod.fst a ⊔ Obs.pull (newEdge f u) b) =
      ν.H a + μ.H (u ⊔ b) - μ.H u := by
  let ρ := glue u hf
  let g := newEdge f u
  let J := Obs.pull Prod.fst a ⊔ Obs.pull g b
  change ρ.H J = _
  calc
    _ = ∑ p, (ρ.w p * (-Real.log (ν.mass a p.1)) +
            ρ.w p * (-Real.log (μ.mass (u ⊔ b) (g p))) -
            ρ.w p * (-Real.log (μ.mass u (g p)))) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : ρ.w p = 0
      · simp [hp]
      have h1 := (old_pres u hf).nonnull hp
      have h2 := (new_pres u hf).nonnull hp
      have i1 : ν.mass a p.1 ≠ 0 := (mass_pos ν a _ h1).ne'
      have i2 : μ.mass u (g p) ≠ 0 := (mass_pos μ u _ h2).ne'
      have i3 : μ.mass (u ⊔ b) (g p) ≠ 0 := (mass_pos μ (u ⊔ b) _ h2).ne'
      have ii := inv_ne_zero i2
      have eq : ρ.mass J p = ν.mass a p.1 * ((μ.mass u (g p))⁻¹ * μ.mass (u ⊔ b) (g p)) :=
        joint_mass u hf a ha b p
      rw [eq, Real.log_mul i1 (mul_ne_zero ii i3),Real.log_mul ii i3,Real.log_inv]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
      exact congrArg₂ (· - ·) (congrArg₂ (· + ·)
        (old_pres u hf (fun t => -Real.log (ν.mass a t)))
        (new_pres u hf (fun t => -Real.log (μ.mass (u ⊔ b) t))))
        (new_pres u hf (fun t => -Real.log (μ.mass u t)))

end Amplify.ChainGlue
