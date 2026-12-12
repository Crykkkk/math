import Amplify.UExec
import Amplify.UReadTree

/-! Uniform charge for a non-halting computation started at an arbitrary
word, using that word's location in the very same finite trace. -/
noncomputable section
namespace Amplify.U.Device
open Classical Finset Tree
variable {Q A B J : Type} [Fintype B] {d : Device Q A B J}
    {δ F : ℝ} {empty : d.State → ℝ} {N : ℕ}

def runBits (c : Trace d.table δ F empty N) (w : List B) (t : ℕ) :=
  c.d true (d.headAt w t) (d.run (d.path w t).q) (d.path w t).stack

variable (c : Trace d.table δ F empty N) (nn : 0 ≤ δ) {w : List B}
include nn

theorem run_step (t : ℕ) (size : 2*(w.length+(t+1)) ≤ N) (live : ¬d.accepts w) :
    2 * runBits c w t ≤ runBits c w (t+1) +
      ((w.length:ℝ)+t+2) * (4096*δ) := by
  let x := d.path w t
  let g : d.Live := ⟨x.guard, fun e => live ((d.accepts_iff w).mpr ⟨t,e⟩)⟩
  let a := d.act g
  let r := Gate.machine d.run x.guard a
  have he : d.M.action (d.path w t).guard = some a := d.act_eq g
  have update : r.Updates x.stack (x.move a).stack := by
    rw [show (x.move a).stack = r.shift x.stack from (Gate.machine_shift _ _ _ _).symm]
    exact r.shift_ok _ (fun _ _ => rfl)
  have old := d.exec_fits w (t:=t) (N:=N) (by omega)
  have dest : r.dest (d.headAt w t) = d.headAt w (t+1) := (d.head_step w he).symm
  have new := d.exec_fits w size
  have p := c.fire (r:=r) ⟨.exec g,rfl⟩ (d.headAt w t) _ _ update old
    (by rw [dest]; exact new.1) (by rw [dest]; exact new.2.1)
  have span : r.span x.stack ≤ w.length + t + 2 := by
    have hs : (x.stack false).length + (x.stack true).length ≤ w.length + t :=
      d.length_bound w t
    cases hd : a.s <;> simp [r,Gate.machine,Rule.span,Rule.moving,hd] <;> omega
  have sp : (r.span x.stack:ℝ) ≤ (w.length:ℝ) + t + 2 := by exact_mod_cast span
  rw [dest] at p
  simp only [runBits,d.path_step w he]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right sp
    (show 0 ≤ 4096*δ by positivity)))
  change _ ≤ c.d true _ (d.run a.q) (x.move a).stack + _
  simpa only [r,Gate.machine,Rule.both,Bool.true_and,Gate.one,Gate.two,Fin.sum_univ_two,
      Fin.sum_univ_one,if_pos,if_neg,show (1 : Fin 2) ≠ 0 by decide, two_mul] using p

theorem run_bound (t : ℕ) (size : 2*(w.length+t) ≤ N) (live : ¬d.accepts w) :
    atStack c w d.table.entry ≤ (1/2:ℝ)^t * F + (w.length + 4 : ℝ) * (4096 * δ) := by
  have he : 0 ≤ 4096*δ := by positivity
  have h (k : ℕ) (hk : k ≤ t) :
      2^k * (runBits c w 0 - ((w.length:ℝ)+3)*(4096*δ)) +
        ((w.length:ℝ)+k+3)*(4096*δ) ≤ runBits c w k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih (by omega),run_step c nn (w:=w) k (by omega) live]
  have ff : runBits c w t ≤ F := (c.bounds _ _ _ _ (d.exec_fits w size)).2
  have bound : 2^t * (runBits c w 0 - ((w.length:ℝ)+3)*(4096*δ)) ≤ F :=
    (le_add_of_nonneg_right (show 0 ≤ ((w.length:ℝ)+t+3)*(4096*δ) by positivity)).trans
      ((h t le_rfl).trans ff)
  have small : runBits c w 0 - ((w.length:ℝ)+3)*(4096*δ) ≤ (1/2:ℝ)^t * F := by
    rw [one_div,inv_pow,inv_mul_eq_div]
    exact (le_div_iff₀' (by positivity : (0:ℝ) < 2^t)).mpr bound
  have ent : atStack c w d.table.entry ≤ runBits c w 0 + 3 * δ :=
    c.entry _ _ (d.pile_left w) (inside (by omega) true)
  linarith only [ent,small,nn]

end Amplify.U.Device
