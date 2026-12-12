import RectangleBath.Entropy

/-!
The last, nonlinear part of the two-row comparison. A mass certificate is
an upper and a lower bound from a coupling that moves at most two rows.
The variable t is the integral of W_A over the one-row event.
-/
noncomputable section
open Real
namespace RectangleBath

/-- A coarse length bound, or an integral certificate for the coupled products. -/
def Cert (L c A B : ℝ) : Prop :=
  (|log A - log B| ≤ (3/2)*L) ∨
  (L ≤ 2 ∧ ∃ t, c*A ≤ t ∧
    B ≤ exp (2*L) * (A - t + exp (-L)*t) ∧
    A - t + exp L * t ≤ exp (2*L) * B)

lemma one_step_discount {L : ℝ} (h : 0 ≤ L) (h' : L ≤ 2) :
    L/3 ≤ 1 - exp (-L) := by
  have p : exp (-L) * (L+1) ≤ 1 := by
    calc
      _ ≤ exp (-L) * exp L :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp L) (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h1 : L * L ≤ L * 2 := mul_le_mul_of_nonneg_left h' h
  apply le_of_mul_le_mul_right _ (show 0 < L+1 by linarith)
  linarith

lemma discount_log {A B L x : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h : B ≤ exp (2*L) * ((1-x) * A)) :
    log B - log A ≤ 2*L-x := by
  have he := exp_pos (2*L)
  have h' : B / (exp (2*L) * A) ≤ 1-x := by
    rw [div_le_iff₀ (mul_pos he ha)]
    convert h using 1
    ring
  have hh := log_le_sub_one_of_pos (div_pos hb (mul_pos he ha))
  rw [log_div hb.ne' (mul_pos he ha).ne', log_mul he.ne' ha.ne', log_exp] at hh
  linarith

theorem Cert.bound {L c A B : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hl : 0 ≤ L) (ha : 0 < A) (hb : 0 < B) (h : Cert L c A B) :
    |log A - log B| ≤ (2-c/3)*L := by
  rcases h with h | ⟨h2,t,ht,hu,hd⟩
  · exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hl)
  have hn := (mul_nonneg hc.le ha.le).trans ht
  have H : c*L ≤ 2 := (mul_le_of_le_one_left hl hc').trans h2
  have h1 : B ≤ exp (2*L) * ((1-c*L/3)*A) := by
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have s := mul_le_mul_of_nonneg_right (one_step_discount hl h2) hn
    linarith [mul_le_mul_of_nonneg_left ht hl]
  have h3 : A ≤ exp (2*L) * ((1-c*L/3)*B) := by
    have aux : (1+c*L)*A ≤ exp (2*L) * B := by
      apply le_trans _ hd
      linarith [mul_le_mul_of_nonneg_right (add_one_le_exp L) hn,
        mul_le_mul_of_nonneg_left ht hl]
    have h4 : 1 ≤ (1-c*L/3)*(1+c*L) := by
      nlinarith [mul_nonneg (mul_nonneg hc.le hl) (sub_nonneg.mpr H)]
    calc
      _ ≤ (1-c*L/3)*(1+c*L)*A := le_mul_of_one_le_left ha.le h4
      _ = (1-c*L/3)*((1+c*L)*A) := mul_assoc _ _ _
      _ ≤ (1-c*L/3)*(exp (2*L)*B) := mul_le_mul_of_nonneg_left aux (by linarith)
      _ = _ := by ring
  exact abs_le.mpr ⟨by linarith [discount_log ha hb h1], by linarith [discount_log hb ha h3]⟩

/-- Turn pointwise bounds on a finite coupling into the integral certificate.
The measure weights can be absorbed into X and Y. -/
theorem of_coupling {ι : Type} [Fintype ι] (L c : ℝ) (X Y G : ι → ℝ)
    (cost : c * (∑ i, X i) ≤ ∑ i, G i)
    (up : ∀ i, Y i ≤ exp (2*L) * (X i - G i + exp (-L)*G i))
    (down : ∀ i, X i - G i + exp L*G i ≤ exp (2*L)*Y i) :
    Cert L c (∑ i, X i) (∑ i, Y i) ∨ 2 < L := by
  rcases le_or_gt L 2 with h|h
  · left; right
    refine ⟨h, ∑ i, G i, cost, ?_, ?_⟩
    · simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] using
        Finset.sum_le_sum (s := Finset.univ) fun i _ => up i
    · simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] using
        Finset.sum_le_sum (s := Finset.univ) fun i _ => down i
  · exact Or.inr h

end RectangleBath
