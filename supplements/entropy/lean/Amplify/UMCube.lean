import Amplify.UTree

/-! Closed dyadic cubes, simultaneous vector digits, and finite prefix coverage, including endpoints. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {J : Type}

def corner (w : List (J → Bool)) : J → ℝ := Tree.xi (fun b => b) w

def cube (w : List (J → Bool)) : Set (J → ℝ) :=
  {x | ∀ j, corner w j ≤ x j ∧ x j ≤ corner w j + (1/2:ℝ)^w.length}

@[simp] theorem corner_nil (j : J) : corner [] j = 0 := rfl

theorem corner_cons (b : J → Bool) (w : List (J → Bool)) (j : J) :
    corner (b::w) j = (corner w j + if b j then 1 else 0)/2 := rfl

theorem corner_append (w u : List (J → Bool)) (j : J) :
    corner (w ++ u) j = corner w j + (1/2:ℝ)^w.length * corner u j := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.cons_append,corner_cons,corner_cons,ih,List.length_cons,pow_succ]
    ring

theorem corner_snoc (w : List (J → Bool)) (b : J → Bool) (j : J) :
    corner (w ++ [b]) j = corner w j + (1/2:ℝ)^(w.length + 1) * (if b j then 1 else 0) := by
  rw [corner_append,corner_cons,corner_nil,pow_succ]
  ring

theorem corner_bounds (w : List (J → Bool)) (j : J) :
    0 ≤ corner w j ∧ corner w j + (1/2:ℝ)^w.length ≤ 1 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [corner_cons,List.length_cons,pow_succ]
    split <;> constructor <;> linarith

variable {x : J → ℝ} {u v : List (J → Bool)}

theorem cube_nil : x ∈ cube [] ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  simp [cube]

theorem cube_prefix (h : x ∈ cube v) (p : u <+: v) : x ∈ cube u := by
  obtain ⟨w,rfl⟩ := p
  intro j
  obtain ⟨lo,hi⟩ := h j
  rw [corner_append] at lo hi
  rw [List.length_append,pow_add] at hi
  have hw := corner_bounds w j
  have hn : 0 ≤ (1/2:ℝ)^u.length := by positivity
  exact ⟨le_trans (le_add_of_nonneg_right (mul_nonneg hn hw.1)) lo,
    by linarith only [hi,mul_le_mul_of_nonneg_left hw.2 hn]⟩

theorem cube_unit (h : x ∈ cube v) (j : J) : 0 ≤ x j ∧ x j ≤ 1 :=
  cube_nil.mp (cube_prefix h List.nil_prefix) j

theorem exists_cube (x : J → ℝ) (h : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (m : ℕ) :
    ∃ v : List (J → Bool), v.length = m ∧ x ∈ cube v := by
  induction m generalizing x with
  | zero => exact ⟨[],rfl,cube_nil.mpr h⟩
  | succ m ih =>
    let b : J → Bool := fun j => decide (1/2 ≤ x j)
    let y : J → ℝ := fun j => 2 * x j - if b j then 1 else 0
    have hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1 := by
      intro j
      simp only [y,b,decide_eq_true_eq]
      split <;> constructor <;> linarith [h j]
    obtain ⟨w,hw,hu⟩ := ih y hy
    refine ⟨b::w,by simp [hw],?_⟩
    intro j
    rw [corner_cons,List.length_cons,pow_succ]
    have hv := hu j
    unfold y at hv
    constructor <;> linarith only [hv]

end Amplify.U.Stream

