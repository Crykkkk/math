import Amplify.UMBall

/-! Selection on generators and finite hulls, followed by absorption of positive defects. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type}
variable {D : List (Letter J) → Prop} {i : ℕ} {P : J → J → ℚ} {a : J → ℚ} {L G : ℕ}

variable [Fintype J] {r : ℝ}

theorem select_exact (tag : Tagged D) (data : Data D i P a)
    (ball : Ball D i P a r) (hr : 0 < r) (hL : 0 < (L:ℝ))
    (hleft : size P ≤ r * ((L:ℝ) * ((mark i:ℝ)^2/4)))
    {x : Input J} (hx : Hull (Tree.generators (fun b => b) D) x) :
    Hull (target D i) (out i P a L G 0 x) := by
  induction hx with
  | zero => rw [out_zero]; exact .zero
  | basic hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    change Hull _ (out _ _ _ _ _ _ (word w))
    obtain ⟨n,h₁,h₂⟩ := tag w hw
    by_cases hn : n = i
    · subst n
      rw [out_word data tag hw h₁]
      exact .basic ⟨w,hw,h₁,rfl⟩
    · rw [out,score_word h₁ h₂,mul_zero,add_zero]
      have ht : 0 < (mark i:ℝ)^2/4 := div_pos (sq_pos_of_pos (mark_pos _)) (by norm_num)
      refine absorb ball (mul_pos hL (ht.trans_le (mark_gap hn))) _ ?_
      intro j
      have hp := proj_bound (P:=P) zero_le_one (decode_bound w) j
      rw [mul_one] at hp
      exact hp.trans (hleft.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mark_gap hn) hL.le) hr.le))
  | add _ _ ih jh =>
    simpa only [zero_add] using (show Hull (target D i) (out i P a L G (0 + 0) _) by
      rw [out_add]; exact .add ih jh)
  | scale c hn _ ih =>
    have e := out_smul (i:=i) (P:=P) (a:=a) (L:=L) (G:=G) c 0
    simp only [mul_zero] at e
    rw [e]
    exact .scale _ hn ih

theorem select_perturb (ball : Ball D i P a r) (hr : 0 < r) {A : ℕ}
    (hright : 3 * size P * ((Tree.factor A:ℝ) + 1) <
      r * ((G:ℝ) - 4 * L * ((Tree.factor A:ℝ) + 1))) {δ : ℝ} (hp : 0 < δ)
    {x y : Input J} (h : ∀ j, |x j - y j| ≤ (Tree.factor A:ℝ)*δ + δ)
    (hy : Hull (target D i) (out i P a L G 0 y)) :
    Hull (target D i) (out i P a L G δ x) := by
  let u := (L:ℝ) * (score i x - score i y) + (G:ℝ)*δ
  let e := (Tree.factor A:ℝ)*δ + δ
  have he : 0 ≤ e := by unfold e; positivity
  have ht : size P * (3*e) < r*u := by
    have h₁ := mul_lt_mul_of_pos_right hright hp
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (score_diff h i)).1
      (show 0 ≤ r*L by positivity)
    unfold e u
    linarith only [h₁,h₂]
  have hu : 0 < u := pos_of_mul_pos_right
    ((mul_nonneg (size_nn P) (by positivity : 0 ≤ 3*e)).trans_lt ht) hr.le
  have hz := absorb ball hu (decode x - decode y) (fun j =>
    (proj_bound (P:=P) (by positivity : 0 ≤ 3*e) (decode_diff h) j).trans ht.le)
  have heq : out i P a L G δ x = out i P a L G 0 y +
      (proj P (decode x - decode y) + u • (fun j => (a j:ℝ))) := by
    simp only [out,u,map_sub,mul_zero,add_zero,mul_sub,add_smul,sub_smul]
    abel
  rw [heq]
  exact .add hy hz

end Amplify.U.Select

