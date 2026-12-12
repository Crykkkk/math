import Amplify.UNGrid

/-! A uniformly bounded additive correction turns the finite integer
certificates into rational directions inside the entropy cone. -/
noncomputable section
namespace Amplify.U.Grid
open Classical Finset Empirical CommonBit Filter Topology
variable {n : ℕ}

def sample (a : Finset (Fin n) → ℚ) (b : Code n) : Profile (Fin n) :=
  fun s => (value b s : ℝ) + (a s:ℝ)

def samples (a : Finset (Fin n) → ℚ) := sample a '' {b | ok b}

theorem obs_nonneg (t : TapeData) (h : 0 < size (weightsOf t)) (s : Finset (Fin n)) :
    0 ≤ observation t h s := (law _ h).shannon.nn _

theorem inside {a : Finset (Fin n) → ℚ} (corr : Corrects a (entropyCone (Fin n))) :
    samples a ⊆ entropyCone (Fin n) := by
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨h,p⟩ := (ok_iff b).mp hb
  let y : Profile (Fin n) := observation b.1 h
  have hy : y ∈ entropyCone (Fin n) := closedCone.basic (observation_raw _ _)
  have z := (entropy _).normalized _ hy
  have hp : 0 < y univ := by
    have q := (p ∅).2
    change (b.2.1+1:ℝ) * y ∅ < (value b ∅+1:ℝ)*y univ at q
    rw [z,mul_zero] at q
    exact pos_of_mul_pos_right q (by positivity)
  have vc : ∀ s, (value b s:ℝ) ≤ (b.2.1+1:ℝ)/y univ*y s ∧
      (b.2.1+1:ℝ)/y univ*y s < (value b s+1:ℝ) := by
    intro s
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,div_lt_iff₀ hp]
    exact p s
  have v0 : (value b ∅:ℝ) = 0 := by
    have e := (vc ∅).1
    rw [z,mul_zero] at e
    exact le_antisymm e (by positivity)
  have p' := corr _ (closedCone.scale (c:=(b.2.1+1:ℝ)/y univ) (by positivity) hy)
    1 one_pos (fun s => (value b s:ℝ)) v0 (by
      intro s
      rw [Pi.smul_apply,smul_eq_mul,abs_le]
      constructor <;> linarith only [(vc s).1,(vc s).2])
  rw [one_smul] at p'
  exact p'

variable (t : TapeData) (h : 0 < size (weightsOf t))

def ratio (s : Finset (Fin n)) := observation t h s / observation (n:=n) t h univ

def roundAt (m : ℕ) : Code n :=
  (t,m,fun i => ⌊(m+1:ℝ) * ratio t h ((idx n).symm i)⌋₊)

theorem value_round (m : ℕ) (s : Finset (Fin n)) :
    value (roundAt t h m) s = ⌊(m+1:ℝ) * ratio t h s⌋₊ := by
  simp [value,roundAt]

theorem rounding (m : ℕ) (s : Finset (Fin n)) :
    (value (roundAt t h m) s:ℝ) ≤ (m+1:ℝ)*ratio t h s ∧
    (m+1:ℝ)*ratio t h s < (value (roundAt t h m) s:ℝ)+1 := by
  rw [value_round]
  refine ⟨Nat.floor_le (mul_nonneg (by positivity)
    (div_nonneg (obs_nonneg _ _ _) (obs_nonneg _ _ _))),Nat.lt_floor_add_one _⟩

theorem valid (pos : 0 < observation (n:=n) t h univ) (m : ℕ) :
    ok (roundAt (n:=n) t h m) := by
  refine (ok_iff _).mpr ⟨h,?_⟩
  intro s
  have p := rounding t h m s
  rw [ratio,← mul_div_assoc,le_div_iff₀ pos,div_lt_iff₀ pos] at p
  exact p

theorem limit (a : Finset (Fin n) → ℚ) :
    Tendsto (fun m => (radius m:ℝ) • sample a (roundAt t h m)) atTop
      (𝓝 (ratio (n:=n) t h)) := by
  let z : ℕ → Finset (Fin n) → ℚ :=
    fun m s => radius m * (value (roundAt t h m) s:ℚ)
  have small : ∀ m s, |(z m s:ℝ) - ratio t h s| ≤ (radius m:ℝ) := by
    intro m s
    have p := rounding t h m s
    have pos := radius_pos m
    have f : (radius m:ℝ)*((m+1:ℝ)*ratio t h s) = ratio t h s := by
      simp [radius,show (m:ℝ)+1 ≠ 0 by positivity]
    have u := mul_le_mul_of_nonneg_left p.1 pos.le
    have v := mul_lt_mul_of_pos_left p.2 pos
    rw [f] at u
    rw [f,mul_add,mul_one] at v
    simp only [z,Rat.cast_mul,Rat.cast_natCast,abs_le]
    constructor <;> linarith only [u,v,pos]
  refine (improve_limit a radius_limit small).congr' (Eventually.of_forall ?_)
  intro m
  funext s
  simp [castQ,improve,z,sample,mul_add]

theorem contains (a : Finset (Fin n) → ℚ) :
    observation t h ∈ closedCone (samples a) := by
  rcases (obs_nonneg t h (univ : Finset (Fin n))).eq_or_lt with z|pos
  · have e : observation (n:=n) t h = 0 := by
      funext s
      refine le_antisymm (le_trans ?_ z.ge) (obs_nonneg _ _ s)
      exact (law _ h).shannon.mono (Finset.sup_mono (Finset.image_mono Fin.val (subset_univ s)))
    rw [e]
    exact closedCone.zero _
  · have v : ratio t h ∈ closedCone (samples a) := by
      apply mem_closure_of_tendsto (limit t h a)
      exact Eventually.of_forall fun m => Hull.scale _ (radius_pos m).le
        (.basic ⟨_,valid t h pos m,rfl⟩)
    have eq : observation (n:=n) t h univ • ratio (n:=n) t h = observation (n:=n) t h := by
      funext s
      rw [Pi.smul_apply,smul_eq_mul,ratio,mul_div_cancel₀ _ pos.ne']
    exact eq ▸ closedCone.scale pos.le v

end Amplify.U.Grid
