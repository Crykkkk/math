import Amplify.Empirical

/-! Exact signs of entropy expressions on integer-weight samples.
We clear the total mass and compare two integers. -/
noncomputable section
namespace Amplify.Empirical
open Classical
variable {Ω ι : Type} [Fintype Ω] (w : Ω → ℕ)

def factor (a : Obs Ω) : ℕ := ∏ x, (fiber w a x) ^ w x

def up (n : ℕ) (p : List (Finset ι)) := n ^ (n*p.length)

def down (v : ι → Obs Ω) (p : List (Finset ι)) : ℕ :=
  (p.map (fun s => factor w (s.sup v))).prod

theorem term_pos (a : Obs Ω) (x : Ω) : 0 < (fiber w a x) ^ w x := by
  by_cases h : w x = 0
  · simp [h]
  exact pow_pos ((Nat.pos_of_ne_zero h).trans_le (fiber_ge w a x)) _

theorem factor_pos (a : Obs Ω) : 0 < factor w a :=
  Finset.prod_pos fun x _ => term_pos w a x

theorem down_pos (v : ι → Obs Ω) (p : List (Finset ι)) : 0 < down w v p := by
  induction p with
  | nil => simp [down]
  | cons s p ih => exact Nat.mul_pos (factor_pos w _) ih

variable (hp : 0 < size w)
include hp

theorem entry (a : Obs Ω) (x : Ω) :
    (size w:ℝ)*((law w hp).w x * (-Real.log ((law w hp).mass a x))) =
      (w x:ℝ)*Real.log (size w) - Real.log ((fiber w a x:ℝ)^w x) := by
  rw [mass]
  change (size w:ℝ)*(((w x:ℝ)/size w)*_) = _
  by_cases hx : w x = 0
  · simp [hx]
  have f := (Nat.pos_of_ne_zero hx).trans_le (fiber_ge w a x)
  have ne : (size w:ℝ) ≠ 0 := by positivity
  rw [Real.log_div (by positivity) ne, Real.log_pow, ← mul_assoc,
    mul_div_cancel₀ _ ne]
  ring

theorem factor_log (a : Obs Ω) :
    (size w:ℝ)*(law w hp).H a =
      (size w:ℝ)*Real.log (size w) - Real.log (factor w a) := by
  unfold Law.H factor
  rw [Finset.mul_sum, Nat.cast_prod, Real.log_prod (fun x _ => by
    exact_mod_cast (term_pos w a x).ne')]
  simp only [Nat.cast_pow, entry w hp, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show ∑ x, (w x:ℝ) = size w by simp [size]]

theorem part_log (v : ι → Obs Ω) (p : List (Finset ι)) :
    (size w:ℝ) * part (law w hp).H v p =
      Real.log (up (size w) p) - Real.log (down w v p) := by
  unfold up
  rw [Nat.cast_pow, Real.log_pow]
  induction p with
  | nil => simp [part,down]
  | cons s p ih =>
    have f := factor_pos w (s.sup v)
    have d := down_pos w v p
    rw [show part (law w hp).H v (s::p) =
      (law w hp).H (s.sup v) + part (law w hp).H v p by rfl]
    rw [show down w v (s::p) = factor w (s.sup v) * down w v p by rfl,
      Nat.cast_mul (factor w (s.sup v)) (down w v p),Real.log_mul (by positivity) (by positivity),
      mul_add,ih,factor_log]
    rw [List.length_cons]
    push_cast
    ring

theorem negative_iff (v : ι → Obs Ω) (P N : List (Finset ι)) :
    score (law w hp) v P N < 0 ↔
      up (size w) P * down w v N < up (size w) N * down w v P := by
  have a : 0 < up (size w) P := pow_pos hp _
  have b : 0 < up (size w) N := pow_pos hp _
  have c := down_pos w v P
  have d := down_pos w v N
  have ns : 0 < (size w:ℝ) := by positivity
  rw [score,linval,sub_neg,← mul_lt_mul_iff_right₀ ns,part_log,part_log,
      ← Nat.cast_lt (α:=ℝ), Nat.cast_mul,Nat.cast_mul,
      ← Real.log_lt_log_iff (show 0 < (up (size w) P : ℝ) * (down w v N : ℝ) by positivity)
        (show 0 < (up (size w) N : ℝ) * (down w v P : ℝ) by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

end Amplify.Empirical
