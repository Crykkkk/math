import Amplify.UCRuns
import Amplify.UCTreeSum

/-!
Truncate each nonhalting run after the length of the chosen word.
Multiplicity is counted per prefix and generation, including revisits.
Only the last generation at each prefix can contribute to the loss.
-/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset

variable {Q A J : Type} (d : Device Q A (J → Bool) J) (v : List (J → Bool))

namespace Execution

def pathWork (w : List (J → Bool)) (x : Config Q A) : ℕ :=
  ∑ t ∈ range (v.length+1), if d.path w t = x then 2^(2*v.length-w.length-t) else 0

def pathLoss (w : List (J → Bool)) (st : Stacks A) : ℕ :=
  if (d.path w v.length).stack = st then 2^(v.length-w.length) else 0

def work (x : Config Q A) := ∑ w ∈ prefixes v, pathWork d v w x
def loss (st : Stacks A) := ∑ w ∈ prefixes v, pathLoss d v w st

theorem finite : {x | work d v x ≠ 0}.Finite := by
  let s := (prefixes v) ×ˢ range (v.length+1)
  apply ((finite_toSet s).image (fun z => d.path z.1 z.2)).subset
  intro x hx
  obtain ⟨w,hw,h⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨(w,t),mem_product.mpr ⟨hw,ht⟩,by
    by_contra e
    exact he (if_neg e)⟩

theorem pathStep (w : List (J → Bool)) (hw : w <+: v) (x : Config Q A) (a : Act Q A)
    (ha : d.M.action x.guard = some a) :
    pathWork d v w x ≤ 2 * pathWork d v w (x.move a) + pathLoss d v w x.stack := by
  unfold pathWork
  rw [sum_range_succ, mul_sum, sum_range_succ' (f:=fun t =>
    2 * (if d.path w t = x.move a then 2^(2*v.length-w.length-t) else 0))]
  apply Nat.add_le_add
  · apply le_trans _ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro t ht
    by_cases e : d.path w t = x
    · have hs : d.M.action (d.path w t).guard = some a := by rw [e,ha]
      rw [if_pos e,d.path_step w hs,e,if_pos rfl,← Nat.pow_succ']
      have h₁ := hw.length_le
      have h₂ := mem_range.mp ht
      exact le_of_eq (congrArg (fun n : ℕ => 2^n) (by omega))
    · rw [if_neg e]; exact Nat.zero_le _
  · by_cases e : d.path w v.length = x
    · rw [if_pos e,pathLoss,e,if_pos rfl,show 2*v.length-w.length-v.length =
        v.length-w.length by omega]
    · rw [if_neg e]; exact Nat.zero_le _

theorem step (x : Config Q A) (a : Act Q A) (h : d.M.action x.guard = some a) :
    work d v x ≤ 2 * work d v (x.move a) + loss d v x.stack := by
  unfold work loss
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun w hw => pathStep d v w (mem_prefixes.mp hw) x a h

variable (good : ∀ w, w <+: v → ¬ d.accepts w)
include good

theorem live (w : List (J → Bool)) (hw : w <+: v) (t : ℕ) :
    d.M.action (d.path w t).guard ≠ none :=
  fun h => good w hw ((d.accepts_iff w).mpr ⟨t,h⟩)

theorem halt (x : Config Q A) (h : d.M.action x.guard = none) : work d v x = 0 := by
  apply sum_eq_zero
  intro w hw
  apply sum_eq_zero
  intro t _
  exact if_neg (fun e => live d v good w (mem_prefixes.mp hw) t (by rw [e,h]))

theorem pathEntry (fresh : Fixed.Fresh d.M) (w : List (J → Bool)) (hw : w <+: v)
    (st : Stacks A) :
    pathWork d v w ⟨d.M.init,st⟩ = if d.pile w = st then mass v w else 0 := by
  rw [pathWork,sum_range_succ']
  have e (t : ℕ) : d.path w (t+1) ≠ ⟨d.M.init,st⟩ := by
    intro hx
    cases ha : d.M.action (d.path w t).guard with
    | none => exact live d v good w hw t ha
    | some a =>
      rw [d.path_step w ha] at hx
      exact fresh _ _ ha (congrArg Config.q hx)
  rw [sum_eq_zero (fun t _ => if_neg (e t))]
  simp [Device.path,Device.initial,mass_prefix hw]

theorem entry (fresh : Fixed.Fresh d.M) (st : Stacks A) :
    work d v ⟨d.M.init,st⟩ = Function.extend d.pile (mass v) (fun _ => 0) st := by
  unfold work
  rw [sum_congr rfl (fun w hw => pathEntry d v good fresh w (mem_prefixes.mp hw) st)]
  by_cases h : ∃ u, d.pile u = st
  · obtain ⟨u,rfl⟩ := h
    rw [d.pile_inj.extend_apply]
    simp only [d.pile_inj.eq_iff,sum_ite_eq']
    split
    · rfl
    · rename_i hu
      exact (mass_outside (mt mem_prefixes.mpr hu)).symm
  · rw [Function.extend_apply' _ _ _ h]
    exact sum_eq_zero (fun w _ => if_neg (fun e => h ⟨w,e⟩))

omit good in
theorem errors (s : Finset (Stacks A)) : ∑ st ∈ s, loss d v st ≤ 2*2^v.length := by
  unfold loss pathLoss
  rw [sum_comm]
  apply le_trans _ (terminal_sum v)
  apply sum_le_sum
  intro w _
  rw [sum_ite_eq]
  split <;> simp

end Execution
end Amplify.U.Stream
