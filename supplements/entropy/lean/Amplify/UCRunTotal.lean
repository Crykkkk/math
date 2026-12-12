import Amplify.UCRunWork

/-! The total size of all truncated machine runs is at most twelve root masses. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset

variable {Q A J : Type}

namespace Execution

def width (st : Stacks A) := 1 + (st false).length + (st true).length

section
variable [Fintype Q] (s : Finset (Stacks A))

def frames (f : Config Q A → ℕ) : ℕ := ∑ st ∈ s, width st * (∑ q, f ⟨q,st⟩)

theorem frames_sum {I : Type} (t : Finset I) (f : I → Config Q A → ℕ) :
    frames s (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, frames s (f i) := by
  unfold frames
  rw [sum_comm (s:=t)]
  refine sum_congr rfl (fun st _ => ?_)
  rw [sum_comm,mul_sum]

theorem frames_atom (x : Config Q A) (m : ℕ) :
    frames s (fun y => if x = y then m else 0) ≤ width x.stack * m := by
  have h (st : Stacks A) :
      (∑ q, if x = (⟨q,st⟩ : Config Q A) then m else 0) =
      if x.stack = st then m else 0 := by
    cases x with
    | mk q u =>
      by_cases e : u = st <;> simp [e]
  unfold frames
  simp_rw [h,mul_ite,mul_zero]
  rw [sum_ite_eq]
  split <;> simp

theorem total (d : Device Q A (J → Bool) J) (v : List (J → Bool)) :
    frames s (work d v) ≤ 12 * 2^(2*v.length) := by
  unfold work
  rw [frames_sum s (prefixes v) (pathWork d v)]
  apply le_trans _ (run_sum v)
  refine sum_le_sum (fun w _ => ?_)
  unfold pathWork
  rw [frames_sum s (range (v.length+1)) (fun t x =>
    if d.path w t = x then 2^(2*v.length-w.length-t) else 0)]
  refine sum_le_sum (fun t _ => (frames_atom s _ _).trans ?_)
  apply Nat.mul_le_mul_right
  have h := d.length_bound w t
  unfold width
  omega

end
end Execution

def runs (d : Device Q A (J → Bool) J) (v : List (J → Bool)) (fresh : Fixed.Fresh d.M)
    (good : ∀ w, w <+: v → ¬ d.accepts w) : Runs d v where
  work := Execution.work d v
  loss := Execution.loss d v
  entry := Execution.entry d v good fresh
  step := Execution.step d v
  halt := Execution.halt d v good
  finite := Execution.finite d v
  total s := (Execution.total s d v).trans (Nat.mul_le_mul_right _ (by decide))
  errors := Execution.errors d v

end Amplify.U.Stream
