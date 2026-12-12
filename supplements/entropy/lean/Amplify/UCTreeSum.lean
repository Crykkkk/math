import Amplify.UCTree

/-!
Exact truncated geometric sums control the number of unmatched roots
and the size of the stack frames in the compact-section construction.
-/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset

theorem half_sum_exact (n : ℕ) :
    (∑ i ∈ range (n+1), 2^(n-i)) + 1 = 2 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,Nat.sub_zero,pow_succ]
    omega

theorem half_weight_exact (n : ℕ) :
    (∑ i ∈ range (n+1), (1+i)*2^(n-i)) + (n+3) = 4 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    have e (i : ℕ) : (1+(i+1))*2^(n+1-(i+1)) = (1+i)*2^(n-i) + 2^(n-i) := by
      rw [Nat.add_sub_add_right,← add_assoc,add_mul,one_mul]
    simp only [e,sum_add_distrib,Nat.sub_zero,Nat.add_zero,one_mul,pow_succ]
    have h := half_sum_exact n
    omega

theorem half_sum (n : ℕ) : (∑ i ∈ range (n+1), 2^(n-i)) ≤ 2 * 2^n :=
  (Nat.le_add_right _ _).trans_eq (half_sum_exact n)

theorem half_weight (n : ℕ) :
    (∑ i ∈ range (n+1), (1+i)*2^(n-i)) ≤ 4 * 2^n :=
  (Nat.le_add_right _ _).trans_eq (half_weight_exact n)

variable {J : Type}

theorem sum_prefixes (v : List (J → Bool)) (f : List (J → Bool) → ℕ) :
    ∑ w ∈ prefixes v, f w = ∑ i ∈ range (v.length+1), f (v.take i) := by
  apply sum_image
  intro i hi j hj e
  have hi' : i ≤ v.length := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' : j ≤ v.length := Nat.le_of_lt_succ (mem_range.mp hj)
  have h := congrArg List.length e
  simpa [List.length_take_of_le hi',List.length_take_of_le hj'] using h

theorem sum_prefix_lengths (v : List (J → Bool)) (f : ℕ → ℕ) :
    ∑ w ∈ prefixes v, f w.length = ∑ i ∈ range (v.length+1), f i := by
  rw [sum_prefixes]
  exact sum_congr rfl (fun i hi => congrArg f
    (List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem terminal_sum (v : List (J → Bool)) :
    ∑ w ∈ prefixes v, 2^(v.length-w.length) ≤ 2*2^v.length := by
  rw [sum_prefix_lengths v (fun i => 2^(v.length-i))]
  exact half_sum _

theorem mass_factor {v w : List (J → Bool)} (h : w <+: v) :
    mass v w = 2^(v.length-w.length) * 2^v.length := by
  rw [mass_prefix h,← pow_add,show 2*v.length-w.length = v.length-w.length + v.length by
    have := h.length_le; omega]

theorem total_mass (v : List (J → Bool)) :
    ∑ w ∈ prefixes v, mass v w ≤ 2*2^(2*v.length) := by
  calc
    _ = (∑ w ∈ prefixes v, 2^(v.length-w.length)) * 2^v.length := by
      rw [sum_mul]
      exact sum_congr rfl (fun _ h => mass_factor (mem_prefixes.mp h))
    _ ≤ 2*2^v.length * 2^v.length := Nat.mul_le_mul_right _ (terminal_sum v)
    _ = _ := by rw [mul_assoc,← pow_add, two_mul v.length]

theorem mass_sum (v : List (J → Bool)) :
    ∑ w ∈ prefixes v, (1+w.length)*mass v w ≤ 4*2^(2*v.length) := by
  calc
    _ = (∑ w ∈ prefixes v, (1+w.length)*2^(v.length-w.length)) * 2^v.length := by
      rw [sum_mul]
      refine sum_congr rfl (fun w h => ?_)
      rw [mass_factor (mem_prefixes.mp h),mul_assoc]
    _ = (∑ i ∈ range (v.length+1), (1+i)*2^(v.length-i)) * 2^v.length := by
      rw [sum_prefix_lengths v (fun i => (1+i)*2^(v.length-i))]
    _ ≤ 4*2^v.length * 2^v.length := Nat.mul_le_mul_right _ (half_weight v.length)
    _ = _ := by rw [mul_assoc,← pow_add, two_mul v.length]

theorem time_sum (n : ℕ) : (∑ t ∈ range (n+1), t*2^(n-t)) ≤ 2 * 2^n := by
  have h := half_weight_exact n
  simp only [add_mul,one_mul,sum_add_distrib] at h
  have u := half_sum_exact n
  omega

theorem run_weight {v w : List (J → Bool)} (h : w <+: v) :
    ∑ t ∈ range (v.length+1), (1+w.length+t)*2^(2*v.length-w.length-t)
      ≤ (2*(1+w.length)+2)*mass v w := by
  let n := v.length
  let k := w.length
  have hk : k ≤ n := h.length_le
  rw [mass_factor h]
  change (∑ t ∈ range (n+1), (1+k+t)*2^(2*n-k-t)) ≤ (2*(1+k)+2)*(2^(n-k)*2^n)
  calc
    _ = 2^(n-k) * ((1+k) * (∑ t ∈ range (n+1), 2^(n-t)) +
        ∑ t ∈ range (n+1), t*2^(n-t)) := by
      rw [mul_sum,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have ht' := mem_range.mp ht
      rw [show 2*n-k-t = n-k+(n-t) by omega,pow_add]
      ring
    _ ≤ 2^(n-k) * ((1+k)*(2*2^n) + 2*2^n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (half_sum n)) (time_sum n))
    _ = _ := by ring

theorem run_sum (v : List (J → Bool)) :
    (∑ w ∈ prefixes v, ∑ t ∈ range (v.length+1),
      (1+w.length+t)*2^(2*v.length-w.length-t)) ≤ 12*2^(2*v.length) := by
  calc
    _ ≤ ∑ w ∈ prefixes v, (2*(1+w.length)+2)*mass v w :=
      sum_le_sum (fun _ h => run_weight (mem_prefixes.mp h))
    _ = 2*(∑ w ∈ prefixes v, (1+w.length)*mass v w) + 2*(∑ w ∈ prefixes v, mass v w) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by have h := mass_sum v; have t := total_mass v; omega

end Amplify.U.Stream
