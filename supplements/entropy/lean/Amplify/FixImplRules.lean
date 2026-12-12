import Amplify.FixImplTape

/-! The local template terms imply all depth-indexed stack transport tests
for any enabled instance whose active interval lies in the window. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

variable [Fintype Q] [Fintype A] [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {δ : ℝ} {z : ℤ} {x : Cfg Q A} {t : ℕ}
    {r : Tag M} {w : Board M L}

namespace Board
variable (w) (a : A) (r : Tag M) (z : ℤ) (x : Cfg Q A) (c : Column) (j : Fin r.l)

abbrev slot := (w.tape a r z x).inst c

theorem pop_dig (d : ℕ) :
    ((w.slot a r z x c).next j).pop.digit d =
    w.u (loc z r.dir (d+1)) (.digit (r.pat.dst c j) r.dir ((x.stack r.dir)[d+1]?)) := by
  change (w.stack (z+offset r.dir) (r.pat.dst c j) r.dir
    ((successor a r x j).stack r.dir)).digit d = _
  simp [stack,successor,Config.move,loc_pop]

theorem pop_edge (d : ℕ) :
    ((w.slot a r z x c).next j).pop.edge d =
    w.e (loc z r.dir (d+1)) r.dir (.d (r.pat.dst c j) r.dir) := by
  change w.e (loc (z+offset r.dir) r.dir d) r.dir (.d _ _) = _
  rw [loc_pop]
  rfl

theorem keep_dig (d : ℕ) :
    ((w.slot a r z x c).next j).keep.digit (d+1) =
    w.u (loc z (!r.dir) d) (.digit (r.pat.dst c j) (!r.dir) ((x.stack (!r.dir))[d]?)) := by
  change (w.stack (z+offset r.dir) (r.pat.dst c j) (!r.dir)
    ((successor a r x j).stack (!r.dir))).digit (d+1) = _
  simp [stack,successor,Config.move,loc_keep]

theorem keep_edge (d : ℕ) :
    ((w.slot a r z x c).next j).keep.edge (d+1) =
    w.e (loc z (!r.dir) d) (!r.dir) (.d (r.pat.dst c j) (!r.dir)) := by
  change w.e (loc (z+offset r.dir) (!r.dir) (d+1)) (!r.dir) (.d _ _) = _
  rw [loc_keep]
  rfl

end Board

def WithinBoard (H : L → ℝ) (δ : ℝ) (a : A) (w : Board M L) (t : ℕ) : Prop :=
  ∀ z ∈ window t, At (bound H δ) a w z

namespace WithinBoard
variable (ok : WithinBoard H δ a w t)
include ok

omit [Fintype Q] [Fintype A] in
theorem stack_background (p : Located t z x) (i : Bool) (c : Column) :
    (w.stack z c i (x.stack i)).Background H δ (x.stack i).length
      (fun d => w.u (loc z i d) (.x c)) := by
  constructor
  · intro d hd
    exact (ok _ (loc_fits (i:=i) p hd)).single.2.2 c i _
  · intro d hd
    rw [loc_next]
    exact ((ok _ (loc_fits (i:=i) p hd.le)).bridge i).1 c

omit [Fintype Q] [Fintype A] in
theorem stack_bridge (p : Located t z x) (i : Bool) (c : Column) (d : ℕ)
    (hd : d < (x.stack i).length) :
    condH H ((w.stack z c i (x.stack i)).incoming (d+1))
      ((w.stack z c i (x.stack i)).edge d) ≤ δ := by
  simp only [Board.stack,loc_next]
  exact ((ok _ (loc_fits p hd.le)).bridge i).2 c

theorem pop_rules (p : Located t z x) (r : Tag M) (c : Column)
    (j : Fin r.l) (d : ℕ) (hd : d < (x.stack r.dir).length) :
    let u := w.slot a r z x c
    condH H ((u.next j).pop.digit d) (u.P j (d+1) ⊔ u.pinc (d+1) ⊔ u.pdig (d+1)) ≤ δ ∧
    condH H ((u.next j).pop.edge d)
      (u.P j (d+1) ⊔ u.P j (d+2) ⊔ u.pinc (d+1) ⊔ u.pedge (d+1)) ≤ δ := by
  have q := ((ok _ (loc_fits p hd)).tail r c r.dir (.inr rfl)).2.2 j
  dsimp only
  rw [Board.pop_dig,Board.pop_edge]
  refine ⟨q.1 _,?_⟩
  have h : (w.slot a r z x c).P j (d+2) =
      w.u (loc z r.dir (d+1)+offset r.dir) (.p (port r c j) r.dir) :=
    congrArg (fun t => w.u t (.p (port r c j) r.dir)) (loc_next z r.dir (d+1))
  rw [h]
  exact q.2

theorem keep_rules (p : Located t z x) (r : Tag M) (c : Column)
    (hb : r.both = true) (j : Fin r.l) (d : ℕ) (hd : d < (x.stack (!r.dir)).length) :
    let u := w.slot a r z x c
    condH H ((u.next j).keep.digit (d+2)) (u.Q j (d+1) ⊔ u.qinc (d+1) ⊔ u.qdig (d+1)) ≤ δ ∧
    condH H ((u.next j).keep.edge (d+2))
      (u.Q j (d+1) ⊔ u.Q j (d+2) ⊔ u.qinc (d+1) ⊔ u.qedge (d+1)) ≤ δ := by
  have q := ((ok _ (loc_fits p hd)).tail r c (!r.dir) (.inl hb)).2.2 j
  dsimp only
  rw [Board.keep_dig,Board.keep_edge]
  refine ⟨q.1 _,?_⟩
  have h : (w.slot a r z x c).Q j (d+2) =
      w.u (loc z (!r.dir) (d+1)+offset (!r.dir)) (.p (port r c j) (!r.dir)) :=
    congrArg (fun t => w.u t (.p (port r c j) (!r.dir))) (loc_next z (!r.dir) (d+1))
  rw [h]
  exact q.2

theorem rules (p : Located t z x) (h : applies a r x) (c : Column) :
    (w.slot a r z x c).Rules H δ := by
  have root := ((ok _ p.head).root r c).2.2.2
  have guard : (w.slot a r z x c).guard = Impl.guard a (w.u z) r c :=
    Board.top_eq a c h
  have poplt {d : ℕ} (e : d < (w.slot a r z x c).p) : d < (x.stack r.dir).length := e
  have keeplt (hb : r.both = true) {d : ℕ} (e : d < (w.slot a r z x c).q) :
      d < (x.stack (!r.dir)).length := by
    change d < (if r.both then (x.stack (!r.dir)).length else 0) at e
    rwa [if_pos hb] at e
  constructor
  · intro i d hd
    exact ok.stack_bridge p r.dir (r.pat.src c i) d (poplt hd)
  · intro hb i d hd
    exact ok.stack_bridge p (!r.dir) (r.pat.src c i) d (keeplt hb hd)
  · intro j
    rw [guard]
    exact (root j).1
  · intro hp j
    have he : x.stack r.dir = [] := List.length_eq_zero_iff.mp hp
    have he' : r.popTop a = none := h.2.1.symm.trans (by simp [he])
    rw [guard,Board.pop_dig,he]
    simpa only [loc_next,loc_zero,List.getElem?_nil] using (root j).2.1 he'
  · intro hp j
    have he : r.popTop a ≠ none := by
      rw [← h.2.1,List.head?_eq_none_iff.ne]
      exact List.ne_nil_of_length_pos (poplt hp)
    have hP : (w.slot a r z x c).P j 1 =
        w.u (z+offset r.dir) (.p (port r c j) r.dir) := by
      change w.u (loc z r.dir 1) _ = _
      simp [loc]
    have hD : (w.slot a r z x c).pedge 0 = srcD (w.e z r.dir) r c r.dir := by
      simp only [Rect.Instruction.pedge,Board.slot,Rect.Tape.inst,Board.tape,
        Function.comp_apply,Board.ev,Board.stack,loc_zero,srcD]
    rw [guard,hP,hD]
    exact (root j).2.2.1 he
  · intro j d hd
    exact (ok.pop_rules p r c j d (poplt hd)).1
  · intro j d hd
    exact (ok.pop_rules p r c j d (Nat.lt_trans (Nat.lt_succ_self _) (poplt hd))).2
  · intro hb j
    have hn : ((w.slot a r z x c).next j).keep.digit 0 =
        w.u (z+offset r.dir) (.digit (r.pat.dst c j) (!r.dir) (some (r.write a))) := by
      simp [Board.slot,Rect.Tape.inst,Board.tape,Board.ev,Board.stack,successor,Config.move]
    rw [guard,hn]
    exact ((root j).2.2.2 hb).1
  · intro hb j
    have hn : ((w.slot a r z x c).next j).keep.edge 0 =
        w.e (z+offset r.dir) (!r.dir) (.d (r.pat.dst c j) (!r.dir)) := by
      simp [Board.slot,Rect.Tape.inst,Board.tape,Board.ev,Board.stack]
    rw [hn]
    exact ((root j).2.2.2 hb).2.1
  · intro hb j
    rw [guard,Board.keep_dig,loc_zero,← List.head?_eq_getElem?,h.2.2 hb]
    exact ((root j).2.2.2 hb).2.2
  · intro hb _ j
    have hQ : (w.slot a r z x c).Q j 1 =
        w.u (z+offset (!r.dir)) (.p (port r c j) (!r.dir)) := by
      change w.u (loc z (!r.dir) 1) _ = _
      simp [loc]
    have hD : (w.slot a r z x c).qedge 0 = srcD (w.e z (!r.dir)) r c (!r.dir) := by
      simp only [Rect.Instruction.qedge,Board.slot,Rect.Tape.inst,Board.tape,
        Function.comp_apply,Board.ev,Board.stack,loc_zero,srcD]
    rw [guard,Board.keep_edge,loc_zero,hQ,hD]
    exact (ok _ p.head).push r c hb j
  · intro hb j d hd
    exact (ok.keep_rules p r c hb j d (keeplt hb hd)).1
  · intro hb j d hd
    exact (ok.keep_rules p r c hb j d (Nat.lt_trans (Nat.lt_succ_self _) (keeplt hb hd))).2

end WithinBoard
end Amplify.Fixed.Impl
