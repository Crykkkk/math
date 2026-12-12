import Amplify.UMForwardGates

/-! The reverse amplification guard. A positive initial potential persists until the first halt. The instruction with zero destination slots makes any such halt impossible. -/
noncomputable section
namespace Amplify.U.Stream.Forward
open Classical Finset
variable {Q A J : Type} [Fintype J] {d : Dev Q A J} {F : ℝ} {e : State Q J → ℝ}
variable (p : GlobalTrace (table d) 0 F e)

theorem fire {r : Rule (State Q J) A} (g : Guard Q A)
    (hr : line d (.execute g) = r)
    (z : ℤ) (s : Stacks A) (h : r.Matches s) :
    (∑ a, p.d r.both z (r.old a) s) ≤
      (∑ j, p.d r.both (r.dest z) (r.new j) (r.shift s)) := by
  have he : (table d).rule (.execute g) = r := hr
  have ht := p.step (.execute g) z s (r.shift s)
  dsimp only at ht
  rw [he] at ht
  simpa only [mul_zero,add_zero] using ht (r.shift_ok _ h)

def running (z : ℤ) (x : Config Q A) := p.d true z (run x.q) x.stack

theorem halt (z : ℤ) (x : Config Q A) (h : d.M.action x.guard = none) :
    running p z x ≤ 0 := by
  have he : line d (.execute x.guard) = reject d.pad x.guard := by
    rw [line,h]; rfl
  have ht := fire p x.guard he z x.stack (fun _ _ => rfl)
  simpa [reject,Rule.both,Gate.one,running,Config.guard] using ht

theorem advance_le (z : ℤ) (x : Config Q A) {a : Act Q A} (h : d.M.action x.guard = some a) :
    running p z x ≤ 2 * running p (z + offset a.s) (x.move a) := by
  have he : line d (.execute x.guard) = advance x.guard a := by
    rw [line,h]; rfl
  have ht := fire p x.guard he z x.stack (fun _ _ => rfl)
  rw [advance_shift] at ht
  change _ ≤ 2 * p.d true (z + offset a.s) (run a.q) (x.move a).stack
  simpa only [advance,Rule.both,Rule.dest,Rule.moving,Bool.true_and,Bool.true_or,if_true,
    Gate.one,Gate.two,Fin.sum_univ_one,Fin.sum_univ_two,if_pos,if_neg,
    show (1:Fin 2) ≠ 0 by decide,two_mul,Config.guard,running] using ht

theorem persists (w : Word J) (hm : 0 < mass p w) (t : ℕ) :
    0 < running p (d.headAt w t) (d.path w t) := by
  induction t with
  | zero =>
    have he := p.entry (-(w.length:ℤ)) (d.pile w) (d.pile_left w)
    rw [mul_zero,add_zero] at he
    exact hm.trans_le he
  | succ t ih =>
    cases h : d.M.action (d.path w t).guard with
    | none => exact absurd ih (not_lt_of_ge (halt p _ _ h))
    | some a =>
      rw [d.head_step w h,d.path_step w h]
      exact pos_of_mul_pos_right (ih.trans_le (advance_le p _ _ h)) (by norm_num)

theorem kill (w : Word J) (h : d.accepts w) : mass p w = 0 := by
  obtain ⟨t,ht⟩ := (d.accepts_iff w).mp h
  refine le_antisymm (le_of_not_gt ?_) ((recurrence p).nn w)
  intro hp
  exact (not_lt_of_ge (halt p _ _ ht)) (persists p w hp t)

end Amplify.U.Stream.Forward

