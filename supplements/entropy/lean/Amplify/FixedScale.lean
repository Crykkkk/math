import Amplify.Amplification
import Amplify.FixedUnary

/-! Selection with finite windows. All the potentials in a window may change
when the window is enlarged. The four boundary readings and the frame cap
alone are shared across all windows. The error e already absorbs K. -/
noncomputable section
namespace Amplify.Fixed

structure Window (n N : ℕ) (Z C D F e : ℝ) where
  L : ℕ → ℝ
  J : ℕ → ℝ
  R : ℕ → ℝ
  X : ℕ → ℝ
  seed : L 0 = Z
  terminal : R 0 = C
  cap : L n ≤ D
  load : ∀ t < n, 4 * L t ≤ L (t+1) + J (t+1) + (t+2:ℝ)*e
  pop : ∀ t, t+1 < n → R (t+1) ≤ 16 * R t + (t+2:ℝ)*e
  entry : ∀ t, t+1 < n → J (t+1) ≤ 16 * R t + (t+2:ℝ)*e
  start : X 0 = J n
  exec : ∀ t < N, 2 * X t ≤ X (t+1) + ((n:ℝ)+t+2)*e
  frame : X N ≤ F

variable {n N : ℕ} {Z C D F e : ℝ}

namespace Window
variable (w : Window n N Z C D F e) (he : 0 ≤ e)
include w he

theorem readback (t : ℕ) (ht : t < n) :
    w.R t + ((t:ℝ)+1)*e ≤ 16^t * (C+e) := by
  induction t with
  | zero => simp [w.terminal]
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih (by omega),w.pop t ht,he,mul_nonneg (Nat.cast_nonneg t) he]

theorem earlier (t : ℕ) (hp : 0 < t) (ht : t < n) :
    w.J t ≤ 16^t * (C+e) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [pow_succ]
    linarith only [w.readback he t (by omega),w.entry t ht,he,
      mul_nonneg (Nat.cast_nonneg t) he]

theorem loading (hC : 0 ≤ C) (t : ℕ) (ht : t+1 ≤ n) :
    4^(t+1) * Z ≤ w.L (t+1) + w.J (t+1) + (16:ℝ)^(t+1)/3*(C+e) +
      (4^(t+1) - ((t:ℝ)+3)/2)*e := by
  induction t with
  | zero =>
    have a := w.load 0 (by omega)
    rw [w.seed] at a
    norm_num at a ⊢
    linarith only [a,he,hC]
  | succ t ih =>
    have h := w.load (t+1) (by omega)
    rw [Nat.cast_succ] at h
    rw [pow_succ 4 (t+1),pow_succ 16 (t+1),Nat.cast_succ]
    linarith only [ih (by omega),h,w.earlier he (t+1) (by omega) (by omega),
      he,mul_nonneg (Nat.cast_nonneg t) he]

theorem execution : 2^N * (w.J n - ((n:ℝ)+3)*e) ≤ F := by
  have aux (t : ℕ) (ht : t ≤ N) :
      2^t * (w.J n - ((n:ℝ)+3)*e) + ((n:ℝ)+t+3)*e ≤ w.X t := by
    induction t with
    | zero => simp [w.start]
    | succ t ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih (by omega), w.exec t (by omega)]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((n:ℝ)+N+3)*e)).trans
    ((aux N le_rfl).trans w.frame)

theorem finite_bound (hn : 0 < n) (hC : 0 ≤ C) :
    2^N * (4^n * Z - D - 16^n/3*(C+e) -
      (4^n + ((n:ℝ)+3))*e) ≤ F := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 2^N))
    (w.execution he)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := w.loading he hC t le_rfl
  have cap := w.cap
  simp only [Nat.succ_eq_add_one] at cap ⊢
  linarith only [h, cap, he, mul_nonneg (Nat.cast_nonneg t) he]
end Window

theorem scale_ge (hn : 0 < n) : (n:ℝ)+3 ≤ 4^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; norm_num
    rw [Nat.cast_succ,pow_succ]
    linarith [ih (by omega), Nat.cast_nonneg (α:=ℝ) n]

theorem select_bound (hn : 0 < n) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hw : ∀ N, Nonempty (Window n N Z C D F e)) :
    3 * 4^n * Z ≤ 3 * D + (4^n)^2 * (C + 3*e) := by
  have h := unbounded_contra (B:=F) (fun N => (hw N).some.finite_bound he hn hC)
  have hu := scale_ge hn
  have hl : (4:ℝ) ≤ 4^n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [show (16:ℝ)^n = (4^n)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num] at h
  have he' : 0 ≤ ((4:ℝ)^n)^2 * e - 4 * 4^n * e := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ (4:ℝ)^n*e by positivity)]
  linarith only [h,he',mul_le_mul_of_nonneg_right hu he,
    (show 0 ≤ (4:ℝ)^n*e by positivity)]

/-- The parity swap only permutes the two upper bounds on the loader. -/
theorem both_parities {Z' C' D' F' : ℝ} (hn : 0 < n) (he : 0 ≤ e)
    (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (h : ∀ N, Nonempty (Window n N Z C D F e))
    (h' : ∀ N, Nonempty (Window n N Z' C' D' F' e)) :
    3 * 4^n * (Z+Z') ≤ (4^n)^2 * (C+C'+6*e) + 3*(D+D') := by
  linarith only [select_bound hn he hC h,select_bound hn he hC' h']

theorem witness_value {u A B : ℝ} (ha : u*A = Z) (hb : B = (u-1)*Z) :
    u^2*A + B - 3*u*Z = -(u+1)*Z := by
  rw [sq,mul_assoc,ha,hb]
  ring

theorem strict_gap {u A B : ℝ} (hu : 0 < u) (hz : 0 < Z)
    (ha : u*A = Z) (hb : B = (u-1)*Z) :
    (u^2*A+B)/(u*Z) = 2 - 1/u ∧ u^2*A+B < 3*u*Z := by
  constructor
  · rw [sq,mul_assoc,ha,hb]
    field_simp
    ring
  · rw [← sub_neg,witness_value ha hb]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hz

end Amplify.Fixed
