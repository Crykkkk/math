import Amplify.Entropy
import Amplify.Score

/-! Approximation of any strict finite violation by integer weights.
Zeros remain zero throughout, so continuity of the logarithm is used
only at strictly positive arguments. -/
noncomputable section
namespace Amplify.Empirical
open Classical Filter Topology
variable {Ω : Type} [Fintype Ω]

theorem sum_div (f : Ω → ℝ) (y : ℝ) :
    (∑ i, f i) / y = ∑ i, f i / y := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

def size (w : Ω → ℕ) := ∑ x, w x

def fiber (w : Ω → ℕ) (a : Obs Ω) (x : Ω) :=
  ∑ y, if Obs.rel a x y then w y else 0

def law (w : Ω → ℕ) (h : 0 < size w) : Law Ω where
  w x := (w x:ℝ) / size w
  nonneg _ := by positivity
  total := by
    rw [← sum_div]
    have e : ∑ x, (w x:ℝ) = size w := by simp [size]
    rw [e,div_self (by positivity)]

theorem mass (w : Ω → ℕ) (h : 0 < size w) (a : Obs Ω) (x : Ω) :
    (law w h).mass a x = (fiber w a x:ℝ) / size w := by
  unfold Law.mass fiber
  rw [Nat.cast_sum, sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [law]
  split <;> simp

theorem fiber_ge (w : Ω → ℕ) (a : Obs Ω) (x : Ω) : w x ≤ fiber w a x := by
  simpa only [Obs.rfl_rel, if_true] using (Finset.single_le_sum
    (f:=fun y => if Obs.rel a x y then w y else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

variable (μ : Law Ω)

def counts (n : ℕ) (x : Ω) := ⌊((n:ℝ)+1)*μ.w x⌋₊

theorem approx (x : Ω) :
    Tendsto (fun n => (counts μ n x:ℝ)/((n:ℝ)+1)) atTop (𝓝 (μ.w x)) := by
  have lo : Tendsto (fun n : ℕ => μ.w x - 1/((n:ℝ)+1)) atTop (𝓝 (μ.w x)) := by
    simpa using (tendsto_const_nhds (x:=μ.w x)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
  · intro n
    dsimp
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)+1),sub_mul,
      div_mul_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    exact (sub_le_iff_le_add.mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le))
  · intro n
    dsimp
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1),mul_comm]
    exact Nat.floor_le (mul_nonneg (by positivity) (μ.nonneg x))

theorem approx_total :
    Tendsto (fun n => (size (counts μ n):ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
  have t := tendsto_finset_sum Finset.univ (fun x _ => approx μ x)
  simpa only [size, Nat.cast_sum, sum_div, μ.total] using t

theorem pos_eventually : ∀ᶠ n in atTop, 0 < size (counts μ n) := by
  filter_upwards [(approx_total μ).eventually_const_lt (by norm_num : (0:ℝ) < 1)] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn

def approximation (n : ℕ) : Law Ω :=
  if h : 0 < size (counts μ n) then law (counts μ n) h else μ

theorem weights (x : Ω) :
    Tendsto (fun n => (approximation μ n).w x) atTop (𝓝 (μ.w x)) := by
  have t := (approx μ x).div (approx_total μ) (by norm_num)
  rw [div_one] at t
  apply t.congr'
  filter_upwards [pos_eventually μ] with n hn
  simp only [approximation, dif_pos hn, law, Pi.div_apply]
  field_simp

theorem masses (a : Obs Ω) (x : Ω) :
    Tendsto (fun n => (approximation μ n).mass a x) atTop (𝓝 (μ.mass a x)) := by
  unfold Law.mass
  apply tendsto_finset_sum
  intro y _
  by_cases h : Obs.rel a x y
  · simp only [if_pos h]; exact weights μ y
  · simp only [if_neg h]; exact tendsto_const_nhds

theorem entropies (a : Obs Ω) :
    Tendsto (fun n => (approximation μ n).H a) atTop (𝓝 (μ.H a)) := by
  unfold Law.H
  apply tendsto_finset_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with e | e
  · have z (n : ℕ) : (approximation μ n).w x = 0 := by
      unfold approximation
      split <;> simp [law,counts,← e]
    simp only [z, ← e, zero_mul]
    exact tendsto_const_nhds
  exact (weights μ x).mul ((masses μ a x).log (μ.mass_pos_of_w_pos a e).ne').neg

variable {ι : Type} (v : ι → Obs Ω)

theorem part_limit (l : List (Finset ι)) :
    Tendsto (fun n => part (approximation μ n).H v l) atTop (𝓝 (part μ.H v l)) := by
  induction l with
  | nil => simp [part]
  | cons s l ih =>
    simpa only [part,List.map_cons,List.sum_cons] using (entropies μ (s.sup v)).add ih

theorem exists_counts (P N : List (Finset ι)) (h : score μ v P N < 0) :
    ∃ (w : Ω → ℕ) (hp : 0 < size w), score (law w hp) v P N < 0 := by
  have e := ((part_limit μ v P).sub (part_limit μ v N)).eventually_lt_const h
  obtain ⟨n,hn,g⟩ := ((pos_eventually μ).and e).exists
  refine ⟨counts μ n, hn, ?_⟩
  simpa only [score,linval,approximation,dif_pos hn] using g

end Amplify.Empirical
