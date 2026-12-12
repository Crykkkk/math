import Amplify.UTree

/-! Exact integer witnesses for the simultaneous tree equations. The
construction takes one word as input. It prepends letters and scales the
previous entire subtree by 2q, never using a common-denominator oracle. -/
noncomputable section
namespace Amplify.U.Tree
open Classical Finset
variable {B J : Type} [Fintype B] [Nonempty B] {bit : B → J → Bool} {v : List B}

namespace Integral

private theorem qpos (B : Type) [Fintype B] [Nonempty B] : 0 < q B :=
  Nat.mul_pos (by decide) Fintype.card_pos

def empty (bit : B → J → Bool) : Integral bit [] where
  W
    | [], none => 1
    | _, _ => 0
  input
    | [] => q B
    | _ => 0
  finite := by
    apply (Set.finite_singleton ([] : List B)).subset
    rintro (_|⟨a,w⟩) ⟨i,hi⟩
    · exact Set.mem_singleton _
    · exact (hi rfl).elim
  support w h := by cases w <;> simp_all
  pos := qpos B
  mass w := by cases w <;> simp
  digit w j := by cases w <;> simp
  root i := by cases i <;> simp [ray,xi]

variable (u : Integral bit v) (b : B)

def addW : List B → Option J → ℕ
  | [], none => 2 * u.W [] none
  | [], some j => u.W [] (some j) + if bit b j then u.W [] none else 0
  | a :: w, i => if a = b then (2*q B) * u.W w i else 0

def addInput : List B → ℕ
  | [] => 0
  | a :: w => if a = b then (2*q B) * u.input w else 0

omit [Nonempty B] in
theorem addFinite : {w | ∃ i, u.addW b w i ≠ 0}.Finite := by
  apply ((u.finite.image (List.cons b)).insert []).subset
  rintro (_|⟨a,w⟩) ⟨i,hi⟩
  · exact Set.mem_insert _ _
  · apply Set.mem_insert_of_mem
    by_cases h : a = b
    · refine ⟨w,⟨i,?_⟩,by rw [h]⟩
      intro hz
      exact hi (by simp [addW,hz])
    · exact (hi (by simp [addW,h])).elim

omit [Nonempty B] in
theorem addMass (w : List B) :
    q B * u.addW b w none = u.addInput b w + ∑ a, u.addW b (w++[a]) none := by
  cases w with
  | nil =>
    simp only [addW,addInput,List.nil_append,zero_add]
    rw [sum_ite_eq' univ b,if_pos (mem_univ b)]
    ring
  | cons a w =>
    by_cases h : a = b
    · simp only [List.cons_append,addW,addInput,if_pos h]
      rw [mul_left_comm, u.mass w, mul_add, Finset.mul_sum]
    · simp [addW,addInput,h]

omit [Nonempty B] in
theorem addDigit (w : List B) (j : J) :
    2*q B * u.addW b w (some j) =
      ∑ a, (u.addW b (w++[a]) (some j) + if bit a j then u.addW b (w++[a]) none else 0) := by
  cases w with
  | nil =>
    rw [sum_eq_single b]
    · simp only [addW,List.nil_append,mul_add]
      split <;> simp
    · intro a _ h
      simp [addW,h]
    · intro nh; exact (nh (mem_univ _)).elim
  | cons a w =>
    by_cases h : a = b
    · simp only [List.cons_append,addW,if_pos h]
      rw [← mul_assoc,mul_assoc, u.digit w j, Finset.mul_sum]
      refine sum_congr rfl ?_
      intro c _
      rw [mul_add]
      split <;> simp
    · simp [addW,h]

omit [Nonempty B] in
theorem addRoot (i : Option J) :
    (u.addW b [] i : ℝ) = 2^(b::v).length * ray bit (b::v) i := by
  cases i with
  | none =>
    simp only [addW,Nat.cast_mul,Nat.cast_ofNat,u.root,ray,List.length_cons,pow_succ]
    ring
  | some j =>
    simp only [addW,Nat.cast_add,u.root,ray,xi,List.length_cons,pow_succ]
    split <;> simp only [u.root,ray,Nat.cast_zero] <;> ring

def cons : Integral bit (b::v) where
  W := u.addW b
  input := u.addInput b
  finite := u.addFinite b
  support w h := by
    cases w with
    | nil => rfl
    | cons a w =>
      by_cases e : a = b
      · have nv : w ≠ v := fun hw => h (by rw [e,hw])
        simp [addInput,u.support w nv]
      · simp [addInput,e]
  pos := by
    simp only [addInput]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (qpos B)) u.pos
  mass := u.addMass b
  digit := u.addDigit b
  root := u.addRoot b

end Integral

/-- A finite solution with all list equations simultaneously exact. -/
theorem integral (bit : B → J → Bool) (v : List B) : Nonempty (Integral bit v) := by
  induction v with
  | nil => exact ⟨Integral.empty bit⟩
  | cons b v ih =>
    obtain ⟨u⟩ := ih
    exact ⟨u.cons b⟩

end Amplify.U.Tree
