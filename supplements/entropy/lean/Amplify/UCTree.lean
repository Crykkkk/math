import Amplify.UMCube

/-!
Integer data for the finite compact-section model. Only the chosen chain
of prefixes is occupied. The sole discrepancy is the terminal mass.
-/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset

variable {J : Type}

def mass (v w : List (J → Bool)) : ℕ :=
  if w <+: v then 2^(2*v.length-w.length) else 0

private def digits : List (J → Bool) → J → ℕ
  | [], _ => 0
  | b :: v, j => digits v j + if b j then 2^v.length else 0

def coord (v w : List (J → Bool)) (j : J) : ℕ :=
  if w <+: v then 2^v.length * digits (v.drop w.length) j else 0

def prefixes (v : List (J → Bool)) : Finset (List (J → Bool)) :=
  (range (v.length+1)).image (fun i => v.take i)

variable {v w : List (J → Bool)}

theorem mem_prefixes : w ∈ prefixes v ↔ w <+: v := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact List.take_prefix _ _
  · intro p
    exact mem_image.mpr ⟨w.length,mem_range.mpr (Nat.lt_succ_of_le p.length_le),
      (List.prefix_iff_eq_take.mp p).symm⟩

theorem mass_prefix (p : w <+: v) : mass v w = 2^(2*v.length-w.length) := if_pos p

theorem mass_support : mass v w ≠ 0 ↔ w <+: v := by
  by_cases p : w <+: v
  · exact iff_of_true (by rw [mass_prefix p]; positivity) p
  · simp [mass,p]

theorem mass_outside (p : ¬ w <+: v) : mass v w = 0 := if_neg p

theorem coord_outside (p : ¬ w <+: v) (j : J) : coord v w j = 0 := if_neg p

theorem mass_bound (v w : List (J → Bool)) : mass v w ≤ 2^(2*v.length-w.length) := by
  unfold mass
  split <;> simp

private theorem digits_spec (v : List (J → Bool)) (j : J) :
    (digits v j : ℝ) = (2:ℝ)^v.length * corner v j := by
  induction v with
  | nil => simp [digits]
  | cons b v ih =>
    rw [digits,List.length_cons,corner_cons,pow_succ,Nat.cast_add,ih]
    by_cases h : b j = true <;> simp [h] <;> ring

theorem coord_spec (v w : List (J → Bool)) (j : J) :
    (coord v w j:ℝ) = (mass v w:ℝ) * corner (v.drop w.length) j := by
  by_cases p : w <+: v
  · rw [mass_prefix p,coord,if_pos p,Nat.cast_mul,digits_spec,List.length_drop,
      show 2*v.length-w.length = v.length + (v.length-w.length) by have := p.length_le; omega]
    push_cast
    rw [pow_add,mul_assoc]
  · rw [coord_outside p,mass_outside p]
    simp

theorem coord_le (v w : List (J → Bool)) (j : J) : coord v w j ≤ mass v w := by
  have h : corner (v.drop w.length) j ≤ 1 :=
    le_trans (le_add_of_nonneg_right (by positivity)) (corner_bounds _ _).2
  have e : (coord v w j:ℝ) ≤ mass v w := by
    rw [coord_spec]
    exact mul_le_of_le_one_right (by positivity) h
  exact_mod_cast e

theorem root_mass (v : List (J → Bool)) : mass v [] = 2^(2*v.length) := by
  simp [mass]

theorem root_coord (v : List (J → Bool)) (j : J) :
    (coord v [] j:ℝ) = 2^(2*v.length) * corner v j := by
  simp [coord_spec,root_mass]

theorem terminal_mass (v : List (J → Bool)) : mass v v = 2^v.length := by
  rw [mass_prefix (List.prefix_refl _),show 2*v.length-v.length = v.length by omega]

theorem terminal_coord (v : List (J → Bool)) (j : J) : coord v v j = 0 := by
  simp [coord,digits]

private theorem only_child (w : List (J → Bool)) (b : J → Bool) (t : List (J → Bool))
    (a : J → Bool) : w ++ [a] <+: w ++ b :: t ↔ a = b := by
  constructor
  · rintro ⟨s,h⟩
    rw [List.append_assoc] at h
    exact (List.cons.inj (List.append_cancel_left h)).1
  · rintro rfl
    exact ⟨t,by simp⟩

private theorem last_child (w : List (J → Bool)) (a : J → Bool) : ¬w ++ [a] <+: w := by
  intro h
  simpa using h.length_le

private theorem next_mass (w : List (J → Bool)) (b : J → Bool) (t : List (J → Bool)) :
    mass (w ++ b::t) w = 2 * mass (w ++ b::t) (w++[b]) := by
  rw [mass_prefix (List.prefix_append _ _),mass_prefix ((only_child _ _ _ _).mpr rfl)]
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [← pow_succ']
  congr 1
  omega

private theorem next_coord (w : List (J → Bool)) (b : J → Bool) (t : List (J → Bool)) (j : J) :
    coord (w ++ b::t) w j = coord (w ++ b::t) (w++[b]) j +
      if b j then mass (w ++ b::t) (w++[b]) else 0 := by
  have h : (w ++ b::t).drop (w++[b]).length = t := by
    rw [show w ++ b::t = (w++[b])++t by simp,List.drop_left]
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_add,coord_spec,coord_spec,List.drop_left,h,corner_cons,next_mass]
  by_cases e : b j = true <;> simp [e] <;> ring

variable [Fintype J]

theorem mass_step (v w : List (J → Bool)) :
    mass v w = 2 * (∑ b, mass v (w++[b])) + if w=v then 2^v.length else 0 := by
  by_cases p : w <+: v
  · obtain ⟨t,rfl⟩ := p
    cases t with
    | nil => simp [terminal_mass,mass_outside (last_child _ _)]
    | cons b t =>
      have hne : w ≠ w ++ b::t := by
        intro e
        have h := congrArg List.length e
        simp at h
      rw [sum_eq_single b,if_neg hne,add_zero,next_mass]
      · intro a _ ha
        exact mass_outside (fun h => ha ((only_child _ _ _ _).mp h))
      · exact fun h => (h (mem_univ _)).elim
  · have h : ∀ b, ¬w++[b] <+: v := fun b hb => p ((List.prefix_append _ _).trans hb)
    have ne : w ≠ v := by rintro rfl; exact p (List.prefix_refl _)
    simp [mass_outside p,fun b => mass_outside (h b),ne]

theorem coord_step (v w : List (J → Bool)) (j : J) :
    coord v w j = ∑ b, (coord v (w++[b]) j + if b j then mass v (w++[b]) else 0) := by
  by_cases p : w <+: v
  · obtain ⟨t,rfl⟩ := p
    cases t with
    | nil =>
      simp [terminal_coord,mass_outside (last_child _ _),coord_outside (last_child _ _)]
    | cons b t =>
      rw [sum_eq_single b,next_coord]
      · intro a _ ha
        have ht : ¬ w++[a] <+: w ++ b::t := fun h => ha ((only_child _ _ _ _).mp h)
        simp [mass_outside ht,coord_outside ht]
      · exact fun h => (h (mem_univ _)).elim
  · have h : ∀ b, ¬w++[b] <+: v := fun b hb => p ((List.prefix_append _ _).trans hb)
    simp [coord_outside p,fun b => coord_outside (h b),fun b => mass_outside (h b)]

end Amplify.U.Stream
