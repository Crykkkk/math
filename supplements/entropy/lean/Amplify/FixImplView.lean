import Amplify.FixImplShift

/-! Realize all named observations as linear maps of the 34 independent
frames. The readout lemmas below express agreement as a kernel condition. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

open Obs
variable (R : Routes M a n)
abbrev Layer := Column → R.Vec

def donors (r : Tag M) (c : Column) (x : R.Layer) : R.Sources r :=
  fun b => x (r.pat.src c b)

def wVal (r : Tag M) (c : Column) (j : Fin r.l) (x : R.Layer) : R.Vec :=
  x (r.pat.dst c j) - R.D (!r.dir) (R.T r j (R.donors r c x))

def pVal (r : Tag M) (c : Column) (j : Fin r.l) (i : Bool) (x : R.Layer) : R.Vec :=
  x (r.pat.dst c j) - R.F r j i (R.donors r c x)

def tVal (r : Tag M) (c : Column) (j : Fin r.l) (x y : R.Layer) : R.Vec :=
  y (r.pat.dst c j) - R.T r j (R.donors r c x)

def dVal (c : Column) (i : Bool) (x y : R.Layer) : R.Vec := y c - R.D i (x c)

def U (z : Bool) : Site M (Obs R.Space)
  | .x c => Frame.X z c
  | .state c q => Frame.hide z c (R.hidden (R.state q))
  | .digit c i b => Frame.hide z c (R.hidden (R.digit i b))
  | .aux c i => Frame.hide z c (R.hidden (R.side i))
  | .w ⟨r,c,j⟩ => read fun x => R.wVal r c j (x z)
  | .p ⟨r,c,j⟩ i => read fun x => R.pVal r c j i (x z)

def E (z : Bool) : Edge M (Obs R.Space)
  | .d c i => read fun x => R.dVal c i (x z) (x (!z))
  | .t ⟨r,c,j⟩ => read fun x => R.tVal r c j (x z) (x (!z))

def values : Values M (Obs R.Space)
  | (z,.inl u) => R.U z u
  | (z,.inr e) => R.E z e

set_option synthInstance.maxSize 2048
instance instSpace : Fintype R.Space := inferInstance
abbrev H := (Law.uniform R.Space).H
abbrev cost := bound R.H 0

variable {R : Routes M a n} {r : Tag M} {j : Fin r.l} {c : Column} {z i : Bool}
    {x y : R.Space}

theorem rel_all {Ω I : Type} [Fintype I] {f : I → Obs Ω} {x y : Ω} :
    rel (univ.sup f) x y ↔ ∀ i, rel (f i) x y := by simp [CQ.rel_fin_sup]

@[simp] theorem donors_sub (r : Tag M) (c : Column) (x y : R.Layer) :
    R.donors r c (x-y) = R.donors r c x - R.donors r c y := rfl

@[simp] theorem donors_zero (r : Tag M) (c : Column) : R.donors r c 0 = 0 := rfl

theorem rel_hide (P : R.V → Slot → Prop) :
    rel (Frame.hide z c (R.hidden P)) x y ↔ R.Supported P ((x-y) z c) := by
  rw [Frame.hide,rel_read]
  constructor
  · intro h k hk
    exact sub_eq_zero.mpr (congrFun h ⟨k,hk⟩)
  · intro h
    funext k
    exact sub_eq_zero.mp (h k.val k.property)

@[simp] theorem rel_x : rel (R.U z (.x c)) x y ↔ x z c = y z c := Iff.rfl

@[simp] theorem rel_state {q : State Q} :
    rel (R.U z (.state c q)) x y ↔ R.Supported (R.state q) ((x-y) z c) := rel_hide _

@[simp] theorem rel_digit {b : Option A} :
    rel (R.U z (.digit c i b)) x y ↔ R.Supported (R.digit i b) ((x-y) z c) := rel_hide _

@[simp] theorem rel_aux :
    rel (R.U z (.aux c i)) x y ↔ R.Supported (R.side i) ((x-y) z c) := rel_hide _

theorem rel_wval : rel (R.U z (.w (port r c j))) x y ↔
    R.wVal r c j (x z) = R.wVal r c j (y z) := Iff.rfl

theorem rel_pval : rel (R.U z (.p (port r c j) i)) x y ↔
    R.pVal r c j i (x z) = R.pVal r c j i (y z) := Iff.rfl

theorem rel_tval : rel (R.E z (.t (port r c j))) x y ↔
    R.tVal r c j (x z) (x (!z)) = R.tVal r c j (y z) (y (!z)) := Iff.rfl

theorem rel_dval : rel (R.E z (.d c i)) x y ↔
    R.dVal c i (x z) (x (!z)) = R.dVal c i (y z) (y (!z)) := Iff.rfl

theorem rel_w : rel (R.U z (.w (port r c j))) x y ↔
    (x-y) z (r.pat.dst c j) = R.D (!r.dir) (R.T r j (R.donors r c ((x-y) z))) := by
  rw [rel_wval,← sub_eq_zero]
  change _ ↔ x z (r.pat.dst c j) - y z (r.pat.dst c j) =
    R.D _ (R.T r j (R.donors r c (x z - y z)))
  rw [wVal,wVal,sub_sub_sub_comm,sub_eq_zero,donors_sub,T_sub,D_sub]

theorem rel_p : rel (R.U z (.p (port r c j) i)) x y ↔
    (x-y) z (r.pat.dst c j) = R.F r j i (R.donors r c ((x-y) z)) := by
  rw [rel_pval,← sub_eq_zero]
  change _ ↔ x z (r.pat.dst c j) - y z (r.pat.dst c j) =
    R.F r j i (R.donors r c (x z - y z))
  rw [pVal,pVal,sub_sub_sub_comm,sub_eq_zero,donors_sub,F_sub]

theorem rel_t : rel (R.E z (.t (port r c j))) x y ↔
    (x-y) (!z) (r.pat.dst c j) = R.T r j (R.donors r c ((x-y) z)) := by
  rw [rel_tval,← sub_eq_zero]
  change _ ↔ x (!z) (r.pat.dst c j) - y (!z) (r.pat.dst c j) =
    R.T r j (R.donors r c (x z - y z))
  rw [tVal,tVal,sub_sub_sub_comm,sub_eq_zero,donors_sub,T_sub]

theorem rel_d : rel (R.E z (.d c i)) x y ↔ (x-y) (!z) c = R.D i ((x-y) z c) := by
  rw [rel_dval,← sub_eq_zero]
  change _ ↔ x (!z) c - y (!z) c = R.D i (x z c - y z c)
  rw [dVal,dVal,sub_sub_sub_comm,sub_eq_zero,D_sub]

@[simp] theorem rel_frames : rel (frames (R.U z)) x y ↔ x z = y z := by
  simp only [frames,rel_all,rel_x,funext_iff]

@[simp] theorem rel_src :
    rel (src (R.U z) r c) x y ↔ R.donors r c (x z) = R.donors r c (y z) := by
  simp only [src,rel_all,rel_x,funext_iff,donors]

theorem rel_srcD (h : rel (srcD (R.E z) r c i) x y) :
    R.donors r c ((x-y) (!z)) = R.Ds r i (R.donors r c ((x-y) z)) :=
  funext fun b => rel_d.mp (rel_all.mp h b)

theorem rel_srcL (h : rel (srcL (R.U z) r c i) x y) :
    ∀ b, R.Supported (R.side i) (R.donors r c ((x-y) z) b) :=
  fun b => rel_aux.mp (rel_all.mp h b)

theorem rel_srcR {d : Option A} (h : rel (srcR (R.U z) r c i d) x y) :
    ∀ b, R.Supported (R.digit i d) (R.donors r c ((x-y) z) b) :=
  fun b => rel_digit.mp (rel_all.mp h b)

theorem rel_guard (h : rel (guard a (R.U z) r c) x y) :
    ∀ b, R.Supported (R.active r) (R.donors r c ((x-y) z) b) := by
  intro b
  have e := (rel_sup _ _ _ _).mp (rel_all.mp h b)
  exact guard_support (rel_state.mp ((rel_sup _ _ _ _).mp e.1).1)
    (rel_digit.mp ((rel_sup _ _ _ _).mp e.1).2) (fun hb => rel_digit.mp (by simpa only [if_pos hb] using e.2))

theorem packet_eq [Fintype Q] [Fintype A] : packet (R.U z) = frames (R.U z) := by
  apply Obs.ext
  intro x y
  rw [packet,rel_all,rel_frames]
  constructor
  · intro h; exact funext fun c => rel_x.mp (h (.x c))
  · intro h k
    cases k with
    | x c => exact congrFun h c
    | state c q => exact funext fun u => congrFun (congrFun h c) u.val
    | digit c i b => exact funext fun u => congrFun (congrFun h c) u.val
    | aux c i => exact funext fun u => congrFun (congrFun h c) u.val
    | w p => obtain ⟨r,c,j⟩ := p; exact rel_wval.mpr (by rw [h])
    | p p i => obtain ⟨r,c,j⟩ := p; exact rel_pval.mpr (by rw [h])

end Amplify.Fixed.Impl.Routes
