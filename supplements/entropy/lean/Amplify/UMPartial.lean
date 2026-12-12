import Amplify.UTree

/-! The finite prefix expansion. Each positive increment is a finite conic combination of actual accepted rays. -/
noncomputable section
namespace Amplify.U.Tree
open Classical Finset
variable {B J : Type} (bit : B → J → Bool) {D : List B → Prop}

def child (b : B) : (Option J → ℝ) →ₗ[ℝ] (Option J → ℝ) where
  toFun x i := match i with
    | none => x none
    | some j => (x (some j) + if bit b j then x none else 0)/2
  map_add' x y := by
    funext i
    cases i with
    | none => rfl
    | some j => cases e : bit b j <;> simp [e] <;> ring
  map_smul' c x := by
    funext i
    cases i with
    | none => rfl
    | some j => cases e : bit b j <;> simp [e] <;> ring

@[simp] theorem child_none (b : B) (x : Option J → ℝ) : child bit b x none = x none := rfl
@[simp] theorem child_some (b : B) (x : Option J → ℝ) (j : J) :
    child bit b x (some j) = (x (some j) + if bit b j then x none else 0)/2 := rfl

theorem child_ray (b : B) (w : List B) : child bit b (ray bit w) = ray bit (b::w) := by
  funext i
  cases i <;> rfl

theorem child_contraction (b : B) {x y : Option J → ℝ} {e : ℝ}
    (h : ∀ i, |x i - y i| ≤ e) (i : Option J) : |child bit b x i - child bit b y i| ≤ e := by
  cases i with
  | none => exact h none
  | some j =>
    have h₁ := abs_le.mp (h (some j))
    have h₂ := abs_le.mp (h none)
    cases eq : bit b j <;> simp only [child_some,eq,if_true,Bool.false_eq_true,if_false]
      <;> rw [abs_le] <;> constructor <;> linarith

def below (D : List B → Prop) (w : List B) : Set (Option J → ℝ) :=
  generators bit (fun s => D (w ++ s))

theorem below_nil (D : List B → Prop) : below bit D [] = generators bit D := by
  simp [below]

theorem child_hull (b : B) (w : List B) {x : Option J → ℝ}
    (h : Hull (below bit D (w ++ [b])) x) :
    Hull (below bit D w) (child bit b x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | basic h =>
    obtain ⟨u,hu,rfl⟩ := h
    exact .basic ⟨b :: u, by simpa [List.append_assoc] using hu, child_ray bit b u⟩
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | scale c hn _ ih => rw [map_smul]; exact .scale _ hn ih

theorem hull_sum {E L : Type} [AddCommMonoid E] [SMul ℝ E] {S : Set E}
    (t : Finset L) (f : L → E) (h : ∀ i ∈ t, Hull S (f i)) :
    Hull S (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable [Fintype B]

def localMass (D : List B → Prop) (a : List B → ℝ) (w : List B) :=
  ((if D w then a w else 0) : ℝ) • ray bit []

def prefixSum (D : List B → Prop) (a : List B → ℝ) (w : List B) : ℕ → Option J → ℝ
  | 0 => 0
  | n+1 => (q B : ℝ)⁻¹ • (localMass bit D a w +
      ∑ b, child bit b (prefixSum D a (w ++ [b]) n))

omit [Fintype B] in
theorem localMass_hull {a : List B → ℝ} {w : List B} (h : 0 ≤ a w) :
    Hull (below bit D w) (localMass bit D a w) := by
  by_cases hw : D w
  · rw [localMass, if_pos hw]
    exact .scale _ h (.basic ⟨[],by simpa using hw,rfl⟩)
  · rw [localMass, if_neg hw, zero_smul]
    exact .zero

theorem prefix_hull (a : List B → ℝ) (w : List B) (n : ℕ)
    (h : ∀ v : List B, v.length < w.length + n → 0 ≤ a v) :
    Hull (below bit D w) (prefixSum bit D a w n) := by
  induction n generalizing w with
  | zero => rw [prefixSum]; exact .zero
  | succ n ih =>
    rw [prefixSum]
    refine .scale _ (by positivity) (.add (localMass_hull bit (h w (by omega))) ?_)
    refine hull_sum _ _ (fun b _ => child_hull bit b w (ih _ ?_))
    intro v hv
    simp only [List.length_append,List.length_cons,List.length_nil] at hv
    exact h v (by omega)

theorem prefix_diff_hull (a : List B → ℝ) (w : List B) (n : ℕ)
    (h : ∀ v, 0 ≤ a v) :
    Hull (below bit D w) (prefixSum bit D a w (n+1) - prefixSum bit D a w n) := by
  induction n generalizing w with
  | zero =>
    rw [show prefixSum bit D a w 0 = 0 from rfl, sub_zero]
    exact prefix_hull _ _ _ _ (fun v _ => h v)
  | succ n ih =>
    have hs : prefixSum bit D a w (n+1) = (q B : ℝ)⁻¹ • (localMass bit D a w +
        ∑ b, child bit b (prefixSum bit D a (w ++ [b]) n)) := by rw [prefixSum]
    rw [prefixSum, hs, ← smul_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine .scale _ (by positivity) (hull_sum _ _ (fun b _ => ?_))
    rw [← map_sub]
    exact child_hull bit b w (ih _)

end Amplify.U.Tree

