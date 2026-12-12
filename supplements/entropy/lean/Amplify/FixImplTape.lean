import Amplify.FixImplChain

/-! Read the old and the successor configurations at their actual tape
locations. Each occurrence of a destination has its own state label. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

abbrev Cfg (Q A : Type) := Config (State Q) A

def applies (a : A) (r : Tag M) (x : Cfg Q A) : Prop :=
  x.q = r.old ∧ (x.stack r.dir).head? = r.popTop a ∧
    (r.both = true → (x.stack (!r.dir)).head? = r.keepTop)

def successor (a : A) (r : Tag M) (x : Cfg Q A) (j : Fin r.l) : Cfg Q A :=
  x.move ⟨r.new j,r.dir,r.write a⟩

def loc (z : ℤ) (i : Bool) (d : ℕ) := z + (d:ℤ) * offset i

@[simp] theorem loc_zero (z : ℤ) (i : Bool) : loc z i 0 = z := by simp [loc]

theorem loc_next (z : ℤ) (i : Bool) (d : ℕ) :
    loc z i (d+1) = loc z i d + offset i := by simp [loc,add_mul,add_assoc]

theorem loc_pop (z : ℤ) (i : Bool) (d : ℕ) :
    loc (z+offset i) i d = loc z i (d+1) := by rw [loc_next]; simp [loc,add_right_comm]

theorem loc_keep (z : ℤ) (i : Bool) (d : ℕ) :
    loc (z+offset i) (!i) (d+1) = loc z (!i) d := by
  rw [loc_next]; simp [loc]; ring

theorem loc_fits {t : ℕ} {z : ℤ} {x : Cfg Q A} (p : Located t z x)
    {d : ℕ} {i : Bool} (h : d ≤ (x.stack i).length) : loc z i d ∈ window t :=
  p.fits i d h

namespace Board
variable (w : Board M L)

def stack (z : ℤ) (c : Column) (i : Bool) (s : List A) : Rect.Stack L where
  digit d := w.u (loc z i d) (.digit c i s[d]?)
  edge d := w.e (loc z i d) i (.d c i)
  incoming d := w.u (loc z i d) (.aux c i)

def ev (z : ℤ) (c : Column) (x : Cfg Q A) (i : Bool) : Rect.Evidence L where
  state := w.u z (.state c x.q)
  pop := w.stack z c i (x.stack i)
  keep := w.stack z c (!i) (x.stack (!i))

variable [SemilatticeSup L] [OrderBot L]

variable [Fintype Q] [Fintype A]

def tape (a : A) (r : Tag M) (z : ℤ) (x : Cfg Q A) : Rect.Tape L r.k r.l where
  pat := r.pat
  h := z
  dir := r.dir
  p := (x.stack r.dir).length
  q := if r.both then (x.stack (!r.dir)).length else 0
  both := r.both
  oneSided := by intro h; simp [h]
  frame t c := w.u t (.x c)
  packet t := packet (w.u t)
  old c := w.ev z c x r.dir
  next j c := w.ev (z+offset r.dir) c (successor a r x j) r.dir
  T c j := w.e z r.dir (.t (port r c j))
  W c j := w.u z (.w (port r c j))
  P c j d := w.u (loc z r.dir d) (.p (port r c j) r.dir)
  Q c j d := w.u (loc z (!r.dir) d) (.p (port r c j) (!r.dir))

def stackEv (z : ℤ) (c : Column) (x : Cfg Q A) (i : Bool) :=
  (w.stack z c i (x.stack i)).evidence (x.stack i).length

def evidence (both : Bool) (z : ℤ) (x : Cfg Q A) (c : Column) :=
  let s := w.u z (.state c x.q)
  if both then s ⊔ w.stackEv z c x false ⊔ w.stackEv z c x true
  else s ⊔ w.stackEv z c x true

def total (H : L → ℝ) (both : Bool) (z : ℤ) (x : Cfg Q A) : ℝ :=
  ∑ c, condH H (w.u z (.x c)) (w.evidence both z x c)

variable {w} {r : Tag M} {z : ℤ} {x : Cfg Q A} {t : ℕ}

omit [Fintype Q] [Fintype A] in
theorem ev_obs (r : Tag M) (z : ℤ) (x : Cfg Q A) (c : Column) (n : ℕ)
    (h : r.both = true → n = (x.stack (!r.dir)).length) :
    (w.ev z c x r.dir).obs r.both (x.stack r.dir).length n = w.evidence r.both z x c := by
  by_cases b : r.both = true
  · rw [h b]
    simp only [Rect.Evidence.obs,ev,evidence,stackEv,b,if_true]
    cases r.dir
    · rfl
    · simp only [Bool.not_true]
      rw [sup_assoc,sup_assoc,sup_comm ((w.stack _ _ true _).evidence _)]
  · have hr : r.dir = true := by cases r <;> simp_all [Tag.dir,Tag.both]
    simp [Rect.Evidence.obs,ev,evidence,stackEv,b,hr]

theorem old_eq (a : A) (c : Column) :
    (w.tape a r z x).move.old c = w.evidence r.both z x c :=
  ev_obs r z x c _ (fun h => if_pos h)

theorem new_eq (a : A) (j : Fin r.l) (c : Column) :
    (w.tape a r z x).move.next j c =
      w.evidence r.both (z+offset r.dir) (successor a r x j) c := by
  have he : ((successor a r x j).stack r.dir).length = (x.stack r.dir).length - 1 := by
    simp [successor,Config.move]
  have e := ev_obs (w:=w) r (z+offset r.dir) (successor a r x j) c
    ((if r.both then (x.stack (!r.dir)).length else 0)+1) (by
      intro h; simp [successor,Config.move,h])
  rw [he] at e
  exact e

theorem before_eq (a : A) (H : L → ℝ) :
    (w.tape a r z x).move.before H = w.total H r.both z x := by
  unfold Rect.Move.before Rect.Move.bits total
  simp only [old_eq]
  rfl

theorem after_eq (a : A) (H : L → ℝ) (j : Fin r.l) :
    (w.tape a r z x).move.after H j = w.total H r.both (z+offset r.dir) (successor a r x j) := by
  unfold Rect.Move.after Rect.Move.targetBits total
  simp only [new_eq]
  rfl

theorem top_eq (a : A) (c : Column) (h : applies a r x) :
    (w.tape a r z x).guard c = guard a (w.u z) r c := by
  apply Finset.sup_congr rfl
  intro i _
  simp only [Rect.Evidence.top,tape,ev,stack,loc_zero,← List.head?_eq_getElem?,h.1,h.2.1]
  by_cases b : r.both = true <;> simp [b,show r.both = true →
    (x.stack (!r.dir)).head? = r.keepTop from h.2.2]

theorem limits (w : Board M L) (a : A) (r : Tag M) (p : Located t z x) :
    -(t:ℤ)-1 ≤ (w.tape a r z x).left ∧ (w.tape a r z x).right ≤ (t:ℤ)+1 := by
  unfold Located at p
  cases d : r.dir <;> cases b : r.both <;>
    simp [Rect.Tape.left,Rect.Tape.right,tape,d,b] <;> omega

theorem inside (w : Board M L) (a : A) (r : Tag M) (p : Located t z x)
    {u : ℤ} (h : u ∈ (w.tape a r z x).sites) : u ∈ window t := by
  obtain ⟨l,r⟩ := limits w a r p
  obtain ⟨a,b⟩ := mem_Icc.mp h
  exact mem_Icc.mpr ⟨l.trans a,b.trans r⟩

end Board
end Amplify.Fixed.Impl
