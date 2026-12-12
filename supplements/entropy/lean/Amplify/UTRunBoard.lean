import Amplify.UTBoard
import Amplify.UTrace

/-! Place each moving instruction on the actual integer board. The missing
stack of a one-sided push contributes only the bottom lattice element.
Consequently no readout of a disabled stack is assumed. -/
noncomputable section
namespace Amplify.UT
open Classical Finset
open U (Table Rule Column bound port)
open Fixed.Rect (Reads Delivery Stack Evidence)
variable {Q A I L : Type} {T : Table Q A I}
    {z lo hi : ℤ} {s t : St A} {i : I} {H : L → ℝ} {δ : ℝ}
    [SemilatticeSup L] [OrderBot L] {w : Board T L}

def dummy (L : Type) [Bot L] : Stack L :=
  ⟨fun _ => ⊥,fun _ => ⊥,fun _ => ⊥⟩

theorem dummyEv : (dummy L).evidence 0 = ⊥ := by
  simp [Stack.evidence,dummy,Finset.range_one]

namespace Board

variable (w) (i : I) (z : ℤ) (s t : St A)

def evidenceAt (c : Column) (q : Q) : Evidence L where
  state := w.u z (.state c q)
  pop := if (T.rule i).pop then w.stack z c (T.rule i).dir (s (T.rule i).dir) else dummy L
  keep := w.stack z c (!(T.rule i).dir) (s (!(T.rule i).dir))

theorem readAt (c : Column) (q : Q)
    (m : (T.rule i).moving = true) (p n : ℕ)
    (hp : p = if (T.rule i).pop then (s (T.rule i).dir).length else 0)
    (hn : (T.rule i).push = true → n = (s (!(T.rule i).dir)).length) :
    (w.evidenceAt i z s c q).obs (T.rule i).push p n =
    w.evidence (T.rule i).both z q s c := by
  subst p
  cases pop : (T.rule i).pop <;> cases push : (T.rule i).push
  · simp [Rule.moving,pop,push] at m
  · have d := (T.rule i).orientPush pop push
    simp [hn push,Evidence.obs,evidenceAt,evidence,stackEv,pop,push,d,Rule.both,dummyEv]
  · have d := (T.rule i).orientPop push
    simp [Evidence.obs,evidenceAt,evidence,stackEv,pop,push,d,Rule.both]
  · rw [hn push]
    cases d : (T.rule i).dir <;>
      simp [Evidence.obs,evidenceAt,evidence,stackEv,pop,push,d,Rule.both,sup_comm,
        sup_left_comm]

variable [Fintype Q] [Fintype A] [Fintype I]

def tape : Tape L (T.rule i).k (T.rule i).l where
  src := (T.rule i).pat.src
  dst := (T.rule i).pat.dst
  src_inj := (T.rule i).pat.src_inj
  src_rot a := (Equiv.addRight ((T.rule i).pat.left a)).bijective
  dst_rot j := (Equiv.addRight ((T.rule i).pat.right j)).bijective
  h := z
  dir := (T.rule i).dir
  p := if (T.rule i).pop then (s (T.rule i).dir).length else 0
  q := if (T.rule i).push then (s (!(T.rule i).dir)).length else 0
  both := (T.rule i).push
  oneSided := by intro h; simp [h]
  frame b c := w.u b (.x c)
  packet := w.packets
  old a c := w.evidenceAt i z s c ((T.rule i).old a)
  next j c := w.evidenceAt i (z+offset (T.rule i).dir) t c ((T.rule i).new j)
  T c j := w.e z (T.rule i).dir (.t (port T i c j))
  W c j := w.u z (.w (port T i c j))
  P c j d := w.u (loc z (T.rule i).dir d) (.p (port T i c j) (T.rule i).dir)
  Q c j d := w.u (loc z (!(T.rule i).dir) d) (.p (port T i c j) (!(T.rule i).dir))

abbrev slot (c : Column) := (w.tape i z s t).inst c

variable {w i z s t}

theorem span_move (m : (T.rule i).moving = true) :
    (w.tape i z s t).span = (T.rule i).span s := by
  rw [Rule.span,if_pos m]
  rfl

theorem old_read (m : (T.rule i).moving = true) (a : Fin (T.rule i).k) (c : Column) :
    (w.tape i z s t).move.old a c = w.evidence (T.rule i).both z ((T.rule i).old a) s c :=
  w.readAt i z s c _ m _ _ rfl (fun h => if_pos h)

theorem new_read (m : (T.rule i).moving = true) (h : Enabled (T.rule i) s t)
    (j : Fin (T.rule i).l) (c : Column) :
    (w.tape i z s t).move.next j c = w.evidence (T.rule i).both
      (z+offset (T.rule i).dir) ((T.rule i).new j) t c := by
  refine w.readAt i _ t c _ m ((w.tape i z s t).p-1) ((w.tape i z s t).q+1) ?_ ?_
  · cases p : (T.rule i).pop
    · simp [tape,p]
    · simp [tape,p,h.pop p]
  · intro b
    simp [tape,b,h.push b]

theorem before_eq (m : (T.rule i).moving = true) (a : Fin (T.rule i).k) :
    (w.tape i z s t).move.before H a = w.total H (T.rule i).both z ((T.rule i).old a) s := by
  unfold Move.before Move.bits total
  simp only [old_read m]
  rfl

theorem after_eq (m : (T.rule i).moving = true) (h : Enabled (T.rule i) s t)
    (j : Fin (T.rule i).l) :
    (w.tape i z s t).move.after H j = w.total H (T.rule i).both
      (z+offset (T.rule i).dir) ((T.rule i).new j) t := by
  unfold Move.after Move.targetBits total
  simp only [new_read m h]
  rfl

theorem top_eq (m : (T.rule i).moving = true) (h : Enabled (T.rule i) s t) (c : Column) :
    (w.tape i z s t).guard c = U.guard (w.u z) i c := by
  have hr := h.top true (.inr rfl)
  apply Finset.sup_congr rfl
  intro a _
  cases pop : (T.rule i).pop <;> cases push : (T.rule i).push
  · simp [Rule.moving,pop,push] at m
  · have d := (T.rule i).orientPush pop push
    simp [Evidence.top,tape,evidenceAt,stack,← List.head?_eq_getElem?,hr,d,pop,push,Rule.both,dummy]
  · have d := (T.rule i).orientPop push
    simp [Evidence.top,tape,evidenceAt,stack,← List.head?_eq_getElem?,hr,d,pop,push,Rule.both]
  · have hl := h.top false (.inl (by simp [Rule.both,pop,push]))
    cases d : (T.rule i).dir <;> simp [Evidence.top,tape,evidenceAt,stack,← List.head?_eq_getElem?,
      hr,hl,d,pop,push,Rule.both,sup_assoc,sup_left_comm,sup_comm]

theorem limits (w : Board T L) (t : St A) (m : (T.rule i).moving = true)
    (p : Fits lo hi (T.rule i) z s) :
    lo ≤ (w.tape i z s t).left ∧ (w.tape i z s t).right ≤ hi := by
  have hh := mem_Icc.mp p.head
  have hn := mem_Icc.mp (p.next m)
  have pp (e : (T.rule i).pop = true) := mem_Icc.mp
    (p.depths _ ((T.rule i).active_pop e) _ le_rfl)
  have pq (e : (T.rule i).push = true) := mem_Icc.mp
    (p.depths _ ((T.rule i).active_push e) _ le_rfl)
  cases d : (T.rule i).dir <;> cases a : (T.rule i).pop <;> cases b : (T.rule i).push <;>
    simp [Tape.left,Tape.right,tape,d,a,b,loc,offset] at pp pq hn ⊢ <;> omega

theorem inside (w : Board T L) (t : St A) (m : (T.rule i).moving = true)
    (p : Fits lo hi (T.rule i) z s) {u : ℤ} (h : u ∈ (w.tape i z s t).sites) :
    u ∈ Icc lo hi := by
  obtain ⟨l,r⟩ := limits w t m p
  obtain ⟨a,b⟩ := mem_Icc.mp h
  exact mem_Icc.mpr ⟨l.trans a,b.trans r⟩

end Board
end Amplify.UT
