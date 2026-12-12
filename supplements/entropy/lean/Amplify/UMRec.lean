import Amplify.UMCube

/-! Streaming recurrences conserve level masses and first moments. Positive mass persists on all prefixes and has arbitrarily deep positive extensions. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {J : Type}

variable [Fintype J]

structure Rec (M : List (J → Bool) → ℝ) (Z : List (J → Bool) → J → ℝ) : Prop where
  nn : ∀ w, 0 ≤ M w
  bounds : ∀ w j, 0 ≤ Z w j ∧ Z w j ≤ M w
  mass : ∀ w, M w = 2 * ∑ b, M (w ++ [b])
  digit : ∀ w j, Z w j = ∑ b, (Z (w ++ [b]) j + if b j then M (w ++ [b]) else 0)

def levelMass (M : List (J → Bool) → ℝ) (w : List (J → Bool)) : ℝ :=
  (2:ℝ)^w.length * M w

def moment (M : List (J → Bool) → ℝ) (Z : List (J → Bool) → J → ℝ)
    (w : List (J → Bool)) (j : J) : ℝ :=
  levelMass M w * corner w j + Z w j

omit [Fintype J] in
theorem scales (w : List (J → Bool)) (M : List (J → Bool) → ℝ) :
    levelMass M w * (1/2:ℝ)^w.length = M w := by
  rw [levelMass,mul_right_comm,← mul_pow]
  norm_num

namespace Rec
variable {M : List (J → Bool) → ℝ} {Z : List (J → Bool) → J → ℝ} {u v : List (J → Bool)}
variable (h : Rec M Z)
include h

theorem at_zero (hv : M v = 0) : Z v = 0 := by
  funext j
  exact le_antisymm ((h.bounds v j).2.trans hv.le) (h.bounds v j).1

theorem zero (h0 : M [] = 0) : Z [] = 0 := h.at_zero h0

theorem parent_pos {b : J → Bool} (hv : 0 < M (v ++ [b])) : 0 < M v := by
  rw [h.mass v]
  exact mul_pos (by norm_num) (hv.trans_le (single_le_sum (f:=fun b => M (v ++ [b]))
    (fun _ _ => h.nn _) (mem_univ b)))

theorem prefix_pos (hv : 0 < M v) (hu : u <+: v) : 0 < M u := by
  obtain ⟨s,rfl⟩ := hu
  induction s using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton l b ih =>
    rw [← List.append_assoc] at hv
    exact ih (h.parent_pos hv)

theorem child_pos (hv : 0 < M v) : ∃ b, 0 < M (v ++ [b]) := by
  by_contra hn
  push_neg at hn
  rw [h.mass v] at hv
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2)
    (sum_nonpos (s:=univ) fun b _ => hn b))) hv

theorem extend_pos (hv : 0 < M v) (n : ℕ) :
    ∃ u, v <+: u ∧ n ≤ u.length ∧ 0 < M u := by
  induction n with
  | zero => exact ⟨v,List.prefix_refl _,Nat.zero_le _,hv⟩
  | succ n ih =>
    obtain ⟨u,hu,hl,hp⟩ := ih
    obtain ⟨b,hb⟩ := h.child_pos hp
    exact ⟨u ++ [b],hu.trans (List.prefix_append _ _),by simpa using Nat.succ_le_succ hl,hb⟩

theorem level_nonneg (w : List (J → Bool)) : 0 ≤ levelMass M w :=
  mul_nonneg (by positivity) (h.nn w)

theorem level_sum (w : List (J → Bool)) :
    levelMass M w = ∑ b, levelMass M (w ++ [b]) := by
  simp only [levelMass,List.length_append,List.length_cons,List.length_nil,pow_succ,
    ← Finset.mul_sum]
  rw [h.mass w,mul_assoc]

theorem moment_sum (w : List (J → Bool)) (j : J) :
    moment M Z w j = ∑ b, moment M Z (w ++ [b]) j := by
  rw [moment,h.level_sum w,h.digit w j,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [moment,corner_snoc,mul_add,← mul_assoc]
  have e : (w ++ [b]).length = w.length + 1 := by simp
  rw [← e,scales]
  split <;> ring

end Rec

end Amplify.U.Stream

