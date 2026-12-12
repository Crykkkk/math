import RectangleBath.Entropy
import Mathlib.Data.Fintype.BigOperators

/-!
Build conditional expectations on a finite nonempty space directly from
an observation. This includes the three row observations of a table.
-/
noncomputable section
open Real Finset
namespace RectangleBath

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  E := {
    toFun := fun f => (∑ x, f x) / Fintype.card Ω
    map_add' := by
      intro f g
      simp [Finset.sum_add_distrib, add_div]
    map_smul' := by
      intro c f
      simp [← Finset.mul_sum, mul_div_assoc] }
  mono := by
    intro f g h
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
  strict := by
    intro f h
    exact div_pos (sum_pos (fun i _ => h i) univ_nonempty) (by positivity)
  one := by
    simp [div_self, (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := Ω)) |>.ne']

variable {I : Type} [DecidableEq I] (obs : Ω → I)

def block (x : Ω) := univ.filter fun y => obs y = obs x
def cond (f : Ω → ℝ) (x : Ω) :=
  (∑ y ∈ block obs x, f y) / (block obs x).card

omit [Nonempty Ω] in
theorem block_pos (x : Ω) : 0 < ((block obs x).card : ℝ) := by
  have h : x ∈ block obs x := by simp [block]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,h⟩)

omit [Nonempty Ω] in
lemma cond_pos {f : Ω → ℝ} (hf : Pos f) : Pos (cond obs f) := by
  intro x
  have h : x ∈ block obs x := by simp [block]
  exact div_pos (sum_pos (fun i _ => hf i) ⟨x,h⟩) (block_pos obs x)

omit [Nonempty Ω] in
lemma cond_same {x y : Ω} (he : obs x = obs y) (f : Ω → ℝ) :
    cond obs f x = cond obs f y := by
  simp only [cond, block, he]

theorem cond_pull (f w : Ω → ℝ) (hw : ∀ x y, obs x = obs y → w x = w y) :
    (uniform Ω).E (fun x => f x * w x) =
      (uniform Ω).E (fun x => cond obs f x * w x) := by
  let M := fun x y => if obs y = obs x then f y * w y / (block obs y).card else 0
  have cols (y : Ω) : ∑ x, M x y = f y * w y := by
    change (∑ x, if obs y = obs x then f y * w y / (block obs y).card else 0) = _
    simp_rw [show ∀ x, (obs y = obs x) ↔ (obs x = obs y) from fun _ => eq_comm]
    rw [← Finset.sum_filter]
    change (∑ _ ∈ block obs y, f y * w y / (block obs y).card) = _
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (block_pos obs y).ne']
  have rows (x : Ω) : ∑ y, M x y = cond obs f x * w x := by
    change (∑ y, if obs y = obs x then f y * w y / (block obs y).card else 0) = _
    rw [← Finset.sum_filter]
    change (∑ y ∈ block obs x, f y * w y / (block obs y).card) = _
    rw [cond, div_mul_eq_mul_div, sum_mul, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro y hy
    have he := (mem_filter.mp hy).2
    rw [div_eq_mul_inv, hw y x he, show block obs y = block obs x by simp only [block, he]]
  change (∑ x, f x * w x) / _ = (∑ x, cond obs f x * w x) / _
  simp_rw [← cols, ← rows]
  rw [sum_comm]

theorem cond_preserves (f : Ω → ℝ) (hf : Dens (uniform Ω) f) :
    Dens (uniform Ω) (cond obs f) := by
  have h := cond_pull obs f (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at h
  exact ⟨cond_pos obs hf.1, h.symm.trans hf.2⟩

def observations {ι : Type} (O : ι → Ω → I) : Scan (uniform Ω) ι where
  P i := cond (O i)
  preserves i := cond_preserves (O i)
  pull i f g _ _ := cond_pull (O i) f _ fun _ _ he => congrArg log (cond_same (O i) he g)

omit [Nonempty Ω] in
theorem cond_scale (f : Ω → ℝ) (a : ℝ) (x : Ω) :
    cond obs (fun z => a * f z) x = a * cond obs f x := by
  simp only [cond, ← Finset.mul_sum, mul_div_assoc]

omit [Nonempty Ω] in
theorem cond_factor (f w : Ω → ℝ) (hw : ∀ x y, obs x = obs y → w x = w y)
    (x : Ω) : cond obs (fun y => w y * f y) x = w x * cond obs f x := by
  rw [cond, cond, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun y hy => by rw [hw y x (mem_filter.mp hy).2]

end RectangleBath
