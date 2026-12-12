import Amplify.UMExact

/-! Rational marks and linear decoding of a single common language of dyadic words. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type}

abbrev Letter (J : Type) := Option (Option J) → Bool
abbrev Input (J : Type) := Option (Option (Option J)) → ℝ
def mark (i : ℕ) : ℚ := (1/2:ℚ)^(i+1)

def word (w : List (Letter J)) : Input J := Tree.ray (fun b => b) w
def decode (x : Input J) (j : J) := 2 * x (some (some (some j))) - x none

def Tagged (D : List (Letter J) → Prop) : Prop :=
  ∀ w, D w → ∃ i : ℕ, word w (some none) = (mark i:ℝ) ∧
    word w (some (some none)) = (mark i:ℝ)^2

def target (D : List (Letter J) → Prop) (i : ℕ) : Set (J → ℝ) :=
  {y | ∃ w, D w ∧ word w (some none) = (mark i:ℝ) ∧ y = decode (word w)}

def score (i : ℕ) (x : Input J) : ℝ :=
  x (some (some none)) - 2 * (mark i:ℝ) * x (some none) + (mark i:ℝ)^2 * x none

theorem mark_pos (i : ℕ) : 0 < (mark i:ℝ) := by unfold mark; positivity

theorem mark_le_one (i : ℕ) : (mark i:ℝ) ≤ 1 := by
  unfold mark
  push_cast
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem mark_succ (i : ℕ) : (mark (i+1):ℝ) = (mark i:ℝ)/2 := by
  unfold mark
  push_cast
  rw [pow_succ]
  ring

theorem mark_antitone : Antitone (fun i => (mark i:ℝ)) := by
  refine antitone_nat_of_succ_le (fun i => ?_)
  rw [mark_succ]
  linarith [mark_pos i]

theorem mark_gap {i n : ℕ} (h : n ≠ i) :
    (mark i:ℝ)^2/4 ≤ ((mark n:ℝ) - (mark i:ℝ))^2 := by
  have hi := mark_pos i
  rcases lt_or_gt_of_ne h with hn | hn
  · have he := mark_antitone (Nat.succ_le_of_lt hn)
    simp only [Nat.succ_eq_add_one,mark_succ] at he
    nlinarith [mul_nonneg (show 0 ≤ (mark n:ℝ) - 2*(mark i:ℝ) by linarith)
      (show 0 ≤ (mark n:ℝ) by linarith)]
  · have he := mark_antitone (Nat.succ_le_of_lt hn)
    simp only [Nat.succ_eq_add_one,mark_succ] at he
    nlinarith [mul_nonneg (show 0 ≤ (mark i:ℝ)/2 - (mark n:ℝ) by linarith)
      (show 0 ≤ 3*(mark i:ℝ)/2 - (mark n:ℝ) by linarith)]

theorem score_word {w : List (Letter J)} {n : ℕ}
    (h₁ : word w (some none) = (mark n:ℝ))
    (h₂ : word w (some (some none)) = (mark n:ℝ)^2) (i : ℕ) :
    score i (word w) = ((mark n:ℝ) - (mark i:ℝ))^2 := by
  rw [score,h₁,h₂,show word w none = 1 from rfl]
  ring

theorem xi_bounds (w : List (Letter J)) (j : Option (Option J)) :
    0 ≤ Tree.xi (fun b : Letter J => b) w j ∧ Tree.xi (fun b : Letter J => b) w j ≤ 1 := by
  induction w with
  | nil => simp [Tree.xi]
  | cons b w ih =>
    rw [Tree.xi]
    split <;> constructor <;> linarith

theorem decode_bound (w : List (Letter J)) (j : J) : |decode (word w) j| ≤ 1 := by
  simp only [decode,word,Tree.ray]
  rw [abs_le]
  constructor <;> linarith [xi_bounds w (some (some j))]

theorem decode_diff {x y : Input J} {e : ℝ} (h : ∀ i, |x i - y i| ≤ e) (j : J) :
    |decode x j - decode y j| ≤ 3*e := by
  rw [decode,decode,abs_le]
  constructor <;> linarith [abs_le.mp (h (some (some (some j)))),abs_le.mp (h none)]

theorem score_diff {x y : Input J} {e : ℝ} (h : ∀ i, |x i - y i| ≤ e) (i : ℕ) :
    |score i x - score i y| ≤ 4*e := by
  have hn := (mark_pos i).le
  have hl := mark_le_one i
  have hu : |(mark i:ℝ) * (x (some none) - y (some none))| ≤ e := by
    rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (h _)
  have hm : |(mark i:ℝ)^2 * (x none - y none)| ≤ e := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hn hl)).trans (h _)
  rw [score,score,abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hm,abs_le.mp (h (some (some none)))]

end Amplify.U.Select

