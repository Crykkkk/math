import Amplify.CQKL
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi

/-! Translation covering for strict index-code improvements. The counting
argument uses only finite sets. No probability or asymptotic coding lemma is
assumed. -/
noncomputable section
namespace Amplify.Index
open Classical Filter

theorem large_fiber {A B : Type} [Fintype B] (s : Finset A) (f : A → B)
    (n : ℕ) (h : Fintype.card B * n < s.card) :
    ∃ b, n < (s.filter (fun a => f a = b)).card := by
  by_contra! hn
  apply h.not_ge
  calc
    s.card = ∑ b : B, (s.filter (fun a => f a = b)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : B, n := Finset.sum_le_sum fun b _ => hn b
    _ = _ := by simp

theorem translate_cover {Z : Type} [Fintype Z] [AddCommGroup Z] (S : Finset Z)
    (m : ℕ) (h : Fintype.card Z * (Fintype.card Z - S.card)^m < Fintype.card Z ^ m) :
    ∃ w : Fin m → Z, ∀ x : Z, ∃ j, x - w j ∈ S := by
  by_contra! hn
  choose x hx using hn
  let e : (Fin m → Z) → Z × (Fin m → ↥(Sᶜ)) :=
    fun f => (x f, fun j => ⟨x f - f j, Finset.mem_compl.mpr (hx f j)⟩)
  have he : Function.Injective e := by
    intro f g hfg
    have xx : x f = x g := congrArg Prod.fst hfg
    funext j
    have d : x f - f j = x g - g j := congrArg (fun z => (z.2 j).val) hfg
    rw [xx] at d
    exact sub_right_injective d
  apply h.not_ge
  simpa [Fintype.card_fun, Fintype.card_prod, Finset.card_compl] using
    Fintype.card_le_of_injective e he

def coverSize (N s : ℕ) :=
  ⌈(Real.log N + 1) * ((N : ℝ) / s)⌉₊

theorem coverSize_ok {N s : ℕ} (hs : 0 < s) (h : s ≤ N) :
    N * (N - s)^coverSize N s < N ^ coverSize N s := by
  have ns : 0 < (s : ℝ) := by exact_mod_cast hs
  have nm : (s : ℝ) ≤ N := by exact_mod_cast h
  have np : 0 < (N : ℝ) := ns.trans_le nm
  let m := coverSize N s
  have cm : (Real.log N + 1) * ((N : ℝ) / s) ≤ m := Nat.le_ceil _
  have ml : Real.log N + 1 ≤ m * ((s : ℝ) / N) := by
    calc
      _ = ((Real.log N + 1) * ((N : ℝ) / s)) * (s / (N : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right cm (by positivity)
  have z : 0 ≤ ((N : ℝ) - s) / N := div_nonneg (sub_nonneg.mpr nm) np.le
  have le : ((N : ℝ) - s) / N ≤ Real.exp (-(s / (N : ℝ))) := by
    rw [sub_div, div_self np.ne']
    linarith [Real.add_one_le_exp (-(s / (N : ℝ)))]
  have zlt : (N : ℝ) * (((N : ℝ) - s) / N)^m < 1 := by
    calc
      _ ≤ (N : ℝ) * Real.exp (-(s / (N : ℝ)))^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z le m) np.le
      _ = Real.exp (Real.log N + m * (-(s / (N : ℝ)))) := by
        rw [Real.exp_add, Real.exp_log np, Real.exp_nat_mul]
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at zlt
  exact_mod_cast (show (N : ℝ) * ((↑(N-s) : ℝ))^m < (N : ℝ)^m by
    rw [Nat.cast_sub h]; exact zlt)

theorem coverSize_small {N s c : ℕ} (hc : 0 < c) (hcs : c < s) (hs : s ≤ N) :
    ∃ b : ℕ, 0 < b ∧ coverSize (N^b) (s^b) * c^b < N^b := by
  have cp : 0 < (c : ℝ) := by exact_mod_cast hc
  have cs : (c : ℝ) < s := by exact_mod_cast hcs
  have sn : (s : ℝ) ≤ N := by exact_mod_cast hs
  have sp := cp.trans cs
  have np := sp.trans_le sn
  have r0 : 0 ≤ (c : ℝ) / s := by positivity
  have r1 : (c : ℝ) / s < 1 := (div_lt_one sp).mpr cs
  have lim : Tendsto (fun b : ℕ => ((b:ℝ) * Real.log N + 2) * ((c:ℝ)/s)^b)
      atTop (nhds 0) := by
    have lm := ((tendsto_self_mul_const_pow_of_lt_one r0 r1).const_mul (Real.log N)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul (2:ℝ))
    simp only [mul_zero, add_zero] at lm
    convert lm using 1
    funext b
    ring
  obtain ⟨b,hb,lt⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  refine ⟨b,hb,?_⟩
  have sr : 1 ≤ (N:ℝ)^b / (s:ℝ)^b :=
    (one_le_div (by positivity)).mpr (pow_le_pow_left₀ sp.le sn b)
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have ln := Real.log_nonneg n1
  have cm : (coverSize (N^b) (s^b) : ℝ) ≤
      ((b:ℝ)*Real.log N + 2) * ((N:ℝ)^b / (s:ℝ)^b) := by
    simp only [coverSize, Nat.cast_pow, Real.log_pow]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  change ((b:ℝ)*Real.log N + 2) * ((c:ℝ)/s)^b < 1 at lt
  have z : (coverSize (N^b) (s^b) : ℝ) * (c:ℝ)^b < (N:ℝ)^b := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right cm (by positivity)
      _ = ((b:ℝ)*Real.log N + 2) * ((c:ℝ)/s)^b * (N:ℝ)^b := by rw [div_pow]; ring
      _ < _ := (mul_lt_mul_of_pos_right lt (by positivity : 0 < (N:ℝ)^b)).trans_eq
        (one_mul _)
  exact_mod_cast z

end Amplify.Index
