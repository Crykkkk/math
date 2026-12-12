import Amplify.UMTag
import Amplify.UCWord

/-!
Integer certificates for synchronized marked words. For a word of length m,
the unsigned value of each coordinate is an integer divided by 2^m.
A rational coordinate is represented by (positive - negative)/(successor d).
-/
noncomputable section
namespace Amplify.U.Select
open Finset

instance letterPrim (d : ℕ) : Primcodable (Letter (Fin d)) :=
  Primcodable.ofEquiv _ (Fintype.equivFin _)

abbrev RatCode (d : ℕ) := Fin d → (ℕ × ℕ) × ℕ

variable {d : ℕ}

/-- Every denominator is positive and the numerator is a difference of naturals. -/
def ratVector (x : RatCode d) (j : Fin d) : ℝ :=
  ((x j).1.1 - (x j).1.2 : ℝ) / ((x j).2 + 1 : ℝ)

namespace Cert

def scale (x : RatCode d) : ℕ := ∏ j, ((x j).2 + 1)

def rest (x : RatCode d) (j : Fin d) : ℕ := ∏ l ∈ univ.erase j, ((x l).2 + 1)

def pos (x : RatCode d) (j : Fin d) := (x j).1.1 * rest x j
def neg (x : RatCode d) (j : Fin d) := (x j).1.2 * rest x j

theorem scale_pos (x : RatCode d) : 0 < scale x :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem scale_mul (x : RatCode d) (j : Fin d) :
    scale x = rest x j * ((x j).2 + 1) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm

theorem clear (x : RatCode d) (j : Fin d) :
    (scale x : ℝ) * ratVector x j = (pos x j:ℝ) - (neg x j:ℝ) := by
  rw [scale_mul x j, ratVector,pos,neg]
  push_cast
  have h : ((x j).2 + 1 : ℝ) ≠ 0 := by positivity
  field_simp

variable {J : Type}

def number (w : List (Letter J)) (j : Option (Option J)) : ℕ :=
  (w.foldr (fun b t => (t.1*2, t.2 + if b j then t.1 else 0)) ((1,0) : ℕ × ℕ)).2

theorem num_aux (w : List (Letter J)) (j : Option (Option J)) :
    (w.foldr (fun b t => (t.1*2, t.2 + if b j then t.1 else 0)) ((1,0) : ℕ × ℕ)).1 =
    2^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.foldr_cons, List.length_cons, ih, pow_succ]

theorem number_cons (b : Letter J) (w : List (Letter J)) (j : Option (Option J)) :
    number (b::w) j = number w j + if b j then 2^w.length else 0 := by
  unfold number
  rw [List.foldr_cons]
  simp only [num_aux]

theorem number_spec (w : List (Letter J)) (j : Option (Option J)) :
    word w (some j) * (2:ℝ)^w.length = number w j := by
  induction w with
  | nil => simp [word, Tree.ray, Tree.xi, number]
  | cons b w ih =>
    rw [List.length_cons, pow_succ, number_cons]
    simp only [word, Tree.ray, Tree.xi] at ih ⊢
    by_cases h : b j = true <;> simp [h] <;> linarith

/-- All coordinates share the same length, with leading zeroes allowed. -/
theorem represent (m : ℕ) (a : Option (Option J) → ℕ) (h : ∀ j, a j < 2^m) :
    ∃ w : List (Letter J), w.length = m ∧ ∀ j, number w j = a j := by
  induction m generalizing a with
  | zero =>
    refine ⟨[],rfl,fun j => ?_⟩
    have hj := h j
    simp at hj
    exact hj.symm
  | succ m ih =>
    let b : Letter J := fun j => decide (2^m ≤ a j)
    let r : Option (Option J) → ℕ := fun j => if 2^m ≤ a j then a j - 2^m else a j
    have hr : ∀ j, r j < 2^m := by
      intro j
      have he := h j
      rw [pow_succ] at he
      unfold r
      split <;> omega
    obtain ⟨w,hw,hv⟩ := ih r hr
    refine ⟨b::w,by simp [hw],fun j => ?_⟩
    rw [number_cons,hw,hv]
    by_cases he : 2^m ≤ a j <;> simp [r,b,he]

def Valid (w : List (Letter (Fin d))) (i : ℕ) (x : RatCode d) : Prop :=
  number w none * 2^(i+1) = 2^w.length ∧
  number w (some none) * (2^(i+1))^2 = 2^w.length ∧
  ∀ j : Fin d, 2 * number w (some (some j)) + 2 * neg x j = 2^w.length + 2 * pos x j

theorem valid_marks {w : List (Letter (Fin d))} {i : ℕ} {x : RatCode d} (h : Valid w i x) :
    word w (some none) = (mark i:ℝ) ∧ word w (some (some none)) = (mark i:ℝ)^2 := by
  have he₁ : (number w none : ℝ) * 2^(i+1) = 2^w.length := by exact_mod_cast h.1
  have he₂ : (number w (some none) : ℝ) * (2^(i+1))^2 = 2^w.length := by exact_mod_cast h.2.1
  rw [← number_spec] at he₁ he₂
  have hp : (2:ℝ)^w.length ≠ 0 := by positivity
  unfold mark
  push_cast
  rw [div_pow, one_pow, div_pow, one_pow]
  constructor
  · rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ hp
    linarith only [he₁]
  · rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ hp
    linarith only [he₂]

def factor (x : RatCode d) (m : ℕ) : ℝ := 2 * (scale x:ℝ) / 2^m

theorem factor_pos (x : RatCode d) (m : ℕ) : 0 < factor x m := by
  have hs := scale_pos x
  unfold factor
  positivity

theorem valid_decode {w : List (Letter (Fin d))} {i : ℕ} {x : RatCode d} (h : Valid w i x) :
    decode (word w) = factor x w.length • ratVector x := by
  funext j
  have he : (2:ℝ) * number w (some (some j)) + 2 * neg x j =
      2^w.length + 2 * pos x j := by exact_mod_cast h.2.2 j
  rw [← number_spec] at he
  simp only [decode, show word w none = 1 from rfl, Pi.smul_apply, smul_eq_mul, factor]
  rw [div_mul_eq_mul_div, mul_assoc, clear, eq_div_iff (by positivity)]
  linarith only [he]

/-- One simultaneous binary word realizes the two tags and all rational entries.
The same common multiplier is positive for every vector, including the zero vector. -/
theorem valid_exists (i : ℕ) (x : RatCode d) :
    ∃ w : List (Letter (Fin d)), Valid w i x := by
  let n := univ.sup (fun j => pos x j + neg x j) + 2*(i+1)
  have hn : 2*(i+1) ≤ n := Nat.le_add_left _ _
  have hb (j : Fin d) : pos x j + neg x j < 2^n := by
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    exact (Finset.le_sup (f := fun j => pos x j + neg x j) (Finset.mem_univ j)).trans
      (Nat.le_add_right _ _)
  let a : Option (Option (Fin d)) → ℕ
    | none => 2^(n+1-(i+1))
    | some none => 2^(n+1-2*(i+1))
    | some (some j) => 2^n + pos x j - neg x j
  have ha : ∀ j, a j < 2^(n+1) := by
    rintro (_|(_|j))
    · exact Nat.pow_lt_pow_right (by decide) (show n+1-(i+1) < n+1 by omega)
    · exact Nat.pow_lt_pow_right (by decide) (show n+1-2*(i+1) < n+1 by omega)
    · have := hb j
      rw [pow_succ]
      change 2^n + pos x j - neg x j < _
      omega
  obtain ⟨w,hw,hv⟩ := represent (n+1) a ha
  refine ⟨w,?_,?_,fun j => ?_⟩
  · rw [hw,hv]
    change 2^(n+1-(i+1)) * 2^(i+1) = _
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  · rw [hw,hv]
    change 2^(n+1-2*(i+1)) * (2^(i+1))^2 = _
    rw [← pow_mul, Nat.mul_comm (i+1) 2, ← pow_add, Nat.sub_add_cancel (by omega)]
  · have := hb j
    rw [hw,hv,pow_succ]
    change 2 * (2^n + pos x j - neg x j) + 2 * neg x j = _
    omega

end Cert
end Amplify.U.Select
