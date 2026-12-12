import Amplify.UTRunBoard

/-! Derive all moving-head recoveries from actual single-site and adjacent
pair tests. No relation between distinct unobserved sites is used. -/
noncomputable section
namespace Amplify.UT
open Classical Finset
open U (Table Rule Column bound port)
open Fixed.Rect (Reads Delivery Stack Evidence Instruction)

variable {Q A I L : Type} {T : Table Q A I}
    {z lo hi : ℤ} {s t : St A} {i : I} {H : L → ℝ} {δ : ℝ}
    [SemilatticeSup L] [OrderBot L] {w : Board T L}
    [Fintype Q] [Fintype A] [Fintype I]

namespace Board
variable (w) (z : ℤ) (c : Column) (j : Fin (T.rule i).l)
  (h : Enabled (T.rule i) s t)

include h in
theorem pop_dig (hp : (T.rule i).pop = true) (d : ℕ) :
    ((w.slot i z s t c).next j).pop.digit d =
    w.u (loc z (T.rule i).dir (d+1))
      (.digit ((T.rule i).pat.dst c j) (T.rule i).dir ((s (T.rule i).dir)[d+1]?)) := by
  simp only [slot,Tape.inst,tape,evidenceAt,if_pos hp,h.pop hp,stack,loc_pop,List.getElem?_tail]

theorem pop_edge (t : St A) (hp : (T.rule i).pop = true) (d : ℕ) :
    ((w.slot i z s t c).next j).pop.edge d =
    w.e (loc z (T.rule i).dir (d+1)) (T.rule i).dir
      (.d ((T.rule i).pat.dst c j) (T.rule i).dir) := by
  simp only [slot,Tape.inst,tape,evidenceAt,if_pos hp,stack,loc_pop]

include h in
theorem keep_dig (hq : (T.rule i).push = true) (d : ℕ) :
    ((w.slot i z s t c).next j).keep.digit (d+1) =
    w.u (loc z (!(T.rule i).dir) d)
      (.digit ((T.rule i).pat.dst c j) (!(T.rule i).dir) ((s (!(T.rule i).dir))[d]?)) := by
  simp [slot,Tape.inst,tape,evidenceAt,h.push hq,stack,loc_keep]

theorem keep_edge (t : St A) (d : ℕ) :
    ((w.slot i z s t c).next j).keep.edge (d+1) =
    w.e (loc z (!(T.rule i).dir) d) (!(T.rule i).dir)
      (.d ((T.rule i).pat.dst c j) (!(T.rule i).dir)) := by
  simp only [slot,Tape.inst,tape,evidenceAt,stack,loc_keep]

theorem old_pop_dig (hp : (T.rule i).pop = true) (d : ℕ) :
    (w.slot i z s t c).pdig d =
    U.srcR (w.u (loc z (T.rule i).dir d)) i c (T.rule i).dir ((s (T.rule i).dir)[d]?) := by
  simp only [Instruction.pdig,slot,Tape.inst,tape,evidenceAt,if_pos hp,stack,U.srcR]

theorem old_pop_edge (hp : (T.rule i).pop = true) (d : ℕ) :
    (w.slot i z s t c).pedge d =
    U.srcD (w.e (loc z (T.rule i).dir d) (T.rule i).dir) i c (T.rule i).dir := by
  simp only [Instruction.pedge,slot,Tape.inst,tape,evidenceAt,if_pos hp,stack,U.srcD]

theorem old_pop_inc (hp : (T.rule i).pop = true) (d : ℕ) :
    (w.slot i z s t c).pinc d =
    U.srcL (w.u (loc z (T.rule i).dir d)) i c (T.rule i).dir := by
  simp only [Instruction.pinc,slot,Tape.inst,tape,evidenceAt,if_pos hp,stack,U.srcL]

end Board

namespace InBounds
variable (ok : InBounds H δ w lo hi)
include ok

theorem pop_rules (p : Fits lo hi (T.rule i) z s) (h : Enabled (T.rule i) s t)
    (hp : (T.rule i).pop = true) (c : Column)
    (j : Fin (T.rule i).l) (d : ℕ) (hd : d < (s (T.rule i).dir).length) :
    let u := w.slot i z s t c
    condH H ((u.next j).pop.digit d) (u.P j (d+1) ⊔ u.pinc (d+1) ⊔ u.pdig (d+1)) ≤ δ ∧
    condH H ((u.next j).pop.edge d)
      (u.P j (d+1) ⊔ u.P j (d+2) ⊔ u.pinc (d+1) ⊔ u.pedge (d+1)) ≤ δ := by
  have a := (T.rule i).active_pop hp
  have q := ((ok _ (p.depths _ a (d+1) hd)).tail i c _ a).2.2 j
  dsimp only
  rw [Board.pop_dig _ _ _ _ h hp,Board.pop_edge _ _ _ _ _ hp,Board.old_pop_inc _ _ _ hp,
    Board.old_pop_dig _ _ _ hp,Board.old_pop_edge _ _ _ hp]
  refine ⟨q.1 _,?_⟩
  have b : (w.slot i z s t c).P j (d+2) =
      w.u (loc z (T.rule i).dir (d+1)+offset (T.rule i).dir)
        (.p (port T i c j) (T.rule i).dir) :=
    congrArg (fun v => w.u v (.p (port T i c j) (T.rule i).dir)) (loc_next z (T.rule i).dir (d+1))
  rw [b]
  exact q.2

theorem keep_rules (p : Fits lo hi (T.rule i) z s) (h : Enabled (T.rule i) s t)
    (hq : (T.rule i).push = true) (c : Column)
    (j : Fin (T.rule i).l) (d : ℕ) (hd : d < (s (!(T.rule i).dir)).length) :
    let u := w.slot i z s t c
    condH H ((u.next j).keep.digit (d+2)) (u.Q j (d+1) ⊔ u.qinc (d+1) ⊔ u.qdig (d+1)) ≤ δ ∧
    condH H ((u.next j).keep.edge (d+2))
      (u.Q j (d+1) ⊔ u.Q j (d+2) ⊔ u.qinc (d+1) ⊔ u.qedge (d+1)) ≤ δ := by
  have a := (T.rule i).active_push hq
  have q := ((ok _ (p.depths _ a (d+1) hd)).tail i c _ a).2.2 j
  dsimp only
  rw [Board.keep_dig _ _ _ _ h hq,Board.keep_edge]
  refine ⟨q.1 _,?_⟩
  have b : (w.slot i z s t c).Q j (d+2) =
      w.u (loc z (!(T.rule i).dir) (d+1)+offset (!(T.rule i).dir))
        (.p (port T i c j) (!(T.rule i).dir)) :=
    congrArg (fun v => w.u v (.p (port T i c j) (!(T.rule i).dir)))
      (loc_next z (!(T.rule i).dir) (d+1))
  rw [b]
  exact q.2

theorem rules (nn : 0 ≤ δ) (p : Fits lo hi (T.rule i) z s) (h : Enabled (T.rule i) s t)
    (m : (T.rule i).moving = true) (c : Column) :
    (w.slot i z s t c).Rules H δ := by
  have root := ((ok _ p.head).root i c m).2.2.2
  have guard : (w.slot i z s t c).guard = U.guard (w.u z) i c := Board.top_eq m h c
  have poplt {d : ℕ} (e : d < (w.slot i z s t c).p) :
      (T.rule i).pop = true ∧ d < (s (T.rule i).dir).length := by
    change d < (if (T.rule i).pop then (s (T.rule i).dir).length else 0) at e
    split at e
    next ep => exact ⟨ep,e⟩
    next => omega
  have keeplt (b : (T.rule i).push = true) {d : ℕ} (e : d < (w.slot i z s t c).q) :
      d < (s (!(T.rule i).dir)).length := by
    change d < (if (T.rule i).push then (s (!(T.rule i).dir)).length else 0) at e
    rwa [if_pos b] at e
  constructor
  · intro a d hd
    obtain ⟨hp,hd'⟩ := poplt hd
    simp only [Board.slot,Tape.inst,Board.tape,Board.evidenceAt,if_pos hp]
    exact ok.stack_bridge p _ ((T.rule i).active_pop hp) _ d hd'
  · intro hb a d hd
    exact ok.stack_bridge p _ ((T.rule i).active_push hb) _ d (keeplt hb hd)
  · intro j
    rw [guard]
    exact (root j).1
  · intro hp j
    by_cases b : (T.rule i).pop = true
    · have e : s (T.rule i).dir = [] := by
        apply List.length_eq_zero_iff.mp
        simpa only [Board.slot,Tape.inst,Board.tape,if_pos b] using hp
      have he : (T.rule i).popTop = none :=
        (h.top _ ((T.rule i).active_pop b)).symm.trans (by simp [e])
      rw [guard,Board.pop_dig _ _ _ _ h b,e]
      simpa only [loc_next,loc_zero,List.getElem?_nil] using (root j).2.1 b he
    · simp only [Board.slot,Tape.inst,Board.tape,Board.evidenceAt,if_neg b,dummy]
      rw [condH_zero H bot_le]
      exact nn
  · intro hp j
    obtain ⟨b,hlt⟩ := poplt hp
    have he : (T.rule i).popTop ≠ none := by
      rw [Rule.popTop,← h.top _ ((T.rule i).active_pop b),List.head?_eq_none_iff.ne]
      exact List.ne_nil_of_length_pos hlt
    have hP : (w.slot i z s t c).P j 1 =
        w.u (z+offset (T.rule i).dir) (.p (port T i c j) (T.rule i).dir) := by
      change w.u (loc z (T.rule i).dir 1) _ = _
      simp [loc]
    rw [guard,hP,Board.old_pop_edge _ _ _ b,loc_zero]
    exact (root j).2.2.1 b he
  · intro j d hd
    obtain ⟨hp,hlt⟩ := poplt hd
    exact (ok.pop_rules p h hp c j d hlt).1
  · intro j d hd
    obtain ⟨hp,hlt⟩ := poplt hd
    exact (ok.pop_rules p h hp c j d (Nat.lt_trans (Nat.lt_succ_self _) hlt)).2
  · intro hb j
    have hn : ((w.slot i z s t c).next j).keep.digit 0 =
        w.u (z+offset (T.rule i).dir)
          (.digit ((T.rule i).pat.dst c j) (!(T.rule i).dir) (some (T.rule i).write)) := by
      simp [Board.slot,Tape.inst,Board.tape,Board.evidenceAt,Board.stack,h.push hb]
    rw [guard,hn]
    exact ((root j).2.2.2 hb).1
  · intro hb j
    have hn : ((w.slot i z s t c).next j).keep.edge 0 =
        w.e (z+offset (T.rule i).dir) (!(T.rule i).dir)
          (.d ((T.rule i).pat.dst c j) (!(T.rule i).dir)) := by
      simp [Board.slot,Tape.inst,Board.tape,Board.evidenceAt,Board.stack]
    rw [hn]
    exact ((root j).2.2.2 hb).2.1
  · intro hb j
    rw [guard,Board.keep_dig _ _ _ _ h hb,loc_zero,← List.head?_eq_getElem?,
      h.top _ ((T.rule i).active_push hb)]
    exact ((root j).2.2.2 hb).2.2
  · intro hb _ j
    have hQ : (w.slot i z s t c).Q j 1 =
        w.u (z+offset (!(T.rule i).dir)) (.p (port T i c j) (!(T.rule i).dir)) := by
      change w.u (loc z (!(T.rule i).dir) 1) _ = _
      simp [loc]
    have hD : (w.slot i z s t c).qedge 0 =
        U.srcD (w.e z (!(T.rule i).dir)) i c (!(T.rule i).dir) := by
      simp only [Instruction.qedge,Board.slot,Tape.inst,Board.tape,Board.evidenceAt,
        Board.stack,loc_zero,U.srcD]
    rw [guard,Board.keep_edge,loc_zero,hQ,hD]
    exact (ok _ p.head).push i c hb j
  · intro hb j d hd
    exact (ok.keep_rules p h hb c j d (keeplt hb hd)).1
  · intro hb j d hd
    exact (ok.keep_rules p h hb c j d (Nat.lt_trans (Nat.lt_succ_self _) (keeplt hb hd))).2

end InBounds
end Amplify.UT
