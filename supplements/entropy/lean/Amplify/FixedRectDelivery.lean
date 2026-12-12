import Amplify.FixedRectStack

/-! Transport all stack evidence from the local readouts of a placement.
The same incoming auxiliaries are used by every destination. Only when the
pop side was nonempty is an extra mask needed at the new head. -/
noncomputable section
namespace Amplify.Fixed.Rect.Instruction
open Finset
variable {L : Type} [SemilatticeSup L] [OrderBot L] {H : L → ℝ} {δ : ℝ}
  {k l m : ℕ} {a : Instruction L k l} {w : L}

theorem known_le : w ≤ a.known w := le_sup_right.trans le_sup_right
theorem aux_le : a.auxiliary ≤ a.known w := le_sup_left.trans le_sup_right

theorem pop_incoming {d : ℕ} (hd : d < a.p) : a.pinc (d+1) ≤ a.known w := by
  apply Finset.sup_le
  intro i hi
  have h := le_sup (f:=fun i => (a.old i).pop.extra a.p ⊔
    if a.both then (a.old i).keep.extra a.q else ⊥) hi
  exact ((a.old i).pop.incoming_le hd).trans (le_sup_left.trans (h.trans aux_le))

theorem keep_incoming (both : a.both = true) {d : ℕ} (hd : d < a.q) :
    a.qinc (d+1) ≤ a.known w := by
  apply Finset.sup_le
  intro i hi
  have h := (le_sup (f:=fun i => (a.old i).pop.extra a.p ⊔
    if a.both then (a.old i).keep.extra a.q else ⊥) hi).trans (aux_le (w:=w))
  rw [if_pos both] at h
  exact ((a.old i).keep.incoming_le hd).trans (le_sup_right.trans h)

namespace Local
variable (r : a.Local H δ m w)
include r

theorem pop_known (i : Fin k) : (a.old i).pop.evidence a.p ≤ w :=
  ((a.old i).pop_le a.both).trans (r.old i)

theorem keep_known (both : a.both = true) (i : Fin k) : (a.old i).keep.evidence a.q ≤ w :=
  ((a.old i).keep_le a.both both).trans (r.old i)

theorem pop_edge_known {d : ℕ} (hd : d < a.p) : a.pedge d ≤ w :=
  Finset.sup_le fun i _ => ((a.old i).pop.edge_le hd).trans (r.pop_known i)

theorem keep_edge_known (both : a.both = true) {d : ℕ} (hd : d < a.q) : a.qedge d ≤ w :=
  Finset.sup_le fun i _ => ((a.old i).keep.edge_le hd).trans (r.keep_known both i)

theorem pop_digit_known {d : ℕ} (hd : d ≤ a.p) : a.pdig d ≤ w :=
  Finset.sup_le fun i _ => ((a.old i).pop.digit_le hd).trans (r.pop_known i)

theorem keep_digit_known (both : a.both = true) {d : ℕ} (hd : d ≤ a.q) : a.qdig d ≤ w :=
  Finset.sup_le fun i _ => ((a.old i).keep.digit_le hd).trans (r.keep_known both i)

theorem pay_aux : Reads H δ (k*m) a.auxiliary w := by
  apply Reads.columns
  intro i
  have hp := (a.old i).pop.extras (r.pop_known i) (r.pop_bridge i)
  have hq : Reads H δ a.q (if a.both then (a.old i).keep.extra a.q else ⊥) w := by
    split
    next hb => exact (a.old i).keep.extras (r.keep_known hb i) (r.keep_bridge hb i)
    next => exact Reads.none rfl
  exact (hp.joined hq).weaken ((Nat.le_succ _).trans r.length)

theorem pay_exposed : Reads H δ l a.exposed (a.auxiliary ⊔ w) := by
  apply Reads.singletons
  intro j
  split
  next hp =>
    exact Reads.one ((sup_le (sup_le r.guard (r.t j)) (r.pop_edge_known hp)).trans
      le_sup_right) (r.reveal hp j)
  next => exact Reads.none rfl

theorem pop_mask_known (j : Fin l) {d : ℕ} (hd : d < a.p) : a.P j (d+1) ≤ a.known w := by
  cases d with
  | zero =>
    have h := le_sup (f:=fun j => if 0 < a.p then a.P j 1 else ⊥) (mem_univ j)
    change (if 0 < a.p then a.P j 1 else ⊥) ≤ a.exposed at h
    rw [if_pos hd] at h
    exact h.trans le_sup_left
  | succ d => exact (r.pop_mask j _ (Nat.succ_pos d) hd).trans known_le

theorem pay_pop (j : Fin l) :
    Reads H δ (2*(a.p-1)+1) ((a.next j).pop.evidence (a.p-1)) (a.known w) := by
  apply Stack.reads
  · intro d hd
    by_cases hp : a.p = 0
    · have h : d = 0 := by omega
      subst d
      exact Reads.one ((sup_le r.guard (r.t j)).trans known_le) (r.empty hp j)
    have h : d < a.p := by omega
    exact Reads.one (sup_le (sup_le (r.pop_mask_known j h) (pop_incoming h))
      ((r.pop_digit_known h).trans known_le)) (r.pop_digit j d h)
  · intro d hd
    have h : d+1 < a.p := by omega
    have h' : d < a.p := by omega
    exact Reads.one (sup_le (sup_le (sup_le (r.pop_mask_known j h') (r.pop_mask_known j h))
      (pop_incoming h')) ((r.pop_edge_known h).trans known_le)) (r.pop_edge j d h)

theorem pay_keep (j : Fin l) (both : a.both = true) :
    Reads H δ (2*(a.q+1)+1) ((a.next j).keep.evidence (a.q+1)) (a.known w) := by
  have hm (t : ℕ) (ht : t < a.q) := (r.keep_mask both j t ht).trans (known_le (a:=a))
  have hw := r.retained both j
  apply Stack.reads
  · intro d hd
    rcases d with _|_|d
    · exact Reads.one ((sup_le r.guard (r.t j)).trans known_le) (r.first both j)
    · exact Reads.one ((sup_le r.guard hw).trans known_le) (r.old_top both j)
    · have h : d < a.q := by omega
      exact Reads.one (sup_le (sup_le (hm d h) (keep_incoming both h))
        ((r.keep_digit_known both h).trans known_le)) (r.keep_digit both j d h)
  · intro d hd
    rcases d with _|_|d
    · exact Reads.one ((sup_le (r.t j) hw).trans known_le) (r.first_edge both j)
    · have h : 0 < a.q := by omega
      exact Reads.one ((sup_le (sup_le (sup_le r.guard hw) (r.keep_mask both j 0 h))
        (r.keep_edge_known both h)).trans known_le) (r.old_edge both h j)
    · have h : d+1 < a.q := by omega
      have h' : d < a.q := by omega
      exact Reads.one (sup_le (sup_le (sup_le (hm d h') (hm (d+1) h))
        (keep_incoming both h')) ((r.keep_edge_known both h).trans known_le))
        (r.keep_edge both j d h)

theorem pay_target (j : Fin l) : Reads H δ (3*m) (a.target j) (a.known w) := by
  have hs := Reads.one ((sup_le r.guard (r.t j)).trans (known_le (a:=a))) (r.state j)
  by_cases h : a.both = true
  · exact (a.next j).reads _ (r.newLength h) hs (r.pay_pop j) (r.pay_keep j)
  · unfold target Evidence.obs
    rw [if_neg h,sup_bot_eq]
    have h0 := r.length
    exact (hs.joined (r.pay_pop j)).weaken (by omega)

theorem delivery : Delivery H δ m k w a.target :=
  ⟨a.auxiliary,a.exposed,r.pay_aux,r.pay_exposed,r.pay_target⟩

end Local
end Amplify.Fixed.Rect.Instruction
