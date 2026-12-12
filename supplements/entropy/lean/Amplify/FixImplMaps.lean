import Amplify.FixImplVec

/-! Sparse binary linear maps on all source slots at once. The inverse
lookup for a destination port is shared by T and by every digit shift. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

variable (R : Routes M a n) (r : Tag M)

def portBit (j : Fin r.l) (x : R.Sources r) (v : R.V) (s : Slot) : Fin 2 :=
  if h : ∃ p, R.assign r p = (j,v) then R.get (x h.choose.1) h.choose.2.val s else 0

def D (i : Bool) (x : R.Vec) : R.Vec :=
  R.extend fun v s => match s with
  | .root => 0
  | .tail b d => if b = i then R.get x v (atDepth i d) else 0

def T (j : Fin r.l) (x : R.Sources r) : R.Vec :=
  R.extend fun v s => match s with
  | .root => R.portBit r j x v .root
  | .tail _ _ => 0

def F (j : Fin r.l) (i : Bool) (x : R.Sources r) : R.Vec :=
  R.extend fun v s => match s with
  | .root => if i = r.dir then R.portBit r j x v (.tail i 0) else 0
  | .tail b d => if b = i then
      if i = r.dir then R.portBit r j x v (.tail i (d+1))
      else match d with
        | 0 => 0
        | t+1 => R.portBit r j x v (.tail i t)
    else 0

def Ds (i : Bool) (x : R.Sources r) : R.Sources r := fun b => R.D i (x b)

variable {R r} {j : Fin r.l} {v : R.V} {p : R.Active r}
    {x y : R.Sources r} {i b : Bool} {d : ℕ}

theorem port_hit (e : R.assign r p = (j,v)) (x : R.Sources r) (s : Slot) :
    R.portBit r j x v s = R.get (x p.1) p.2.val s := by
  have h : ∃ q, R.assign r q = (j,v) := ⟨p,e⟩
  have eq := (R.assign r).injective (h.choose_spec.trans e.symm)
  rw [portBit,dif_pos h,eq]

theorem port_miss (e : ¬ ∃ q, R.assign r q = (j,v)) (x : R.Sources r) (s : Slot) :
    R.portBit r j x v s = 0 := dif_neg e

theorem port_step (e : R.assign r p = (j,v)) :
    (R.loc p.2.val).reaches (R.loc v) a r j := by
  simpa [e] using R.step r p

@[simp] theorem port_sub (j : Fin r.l) (x y : R.Sources r) (v : R.V) (s : Slot) :
    R.portBit r j (x-y) v s = R.portBit r j x v s - R.portBit r j y v s := by
  unfold portBit
  split <;> simp

@[simp] theorem D_sub (i : Bool) (x y : R.Vec) :
    R.D i (x-y) = R.D i x - R.D i y := by
  refine vec_ext (clean_extend _) (clean_sub (clean_extend _) (clean_extend _)) ?_
  intro v s h
  cases s with
  | root => simp [D,h]
  | tail b d =>
    by_cases e : b = i
    · subst b; simp [D,h]
    · simp [D,h,e]

@[simp] theorem T_sub (j : Fin r.l) (x y : R.Sources r) :
    R.T r j (x-y) = R.T r j x - R.T r j y := by
  refine vec_ext (clean_extend _) (clean_sub (clean_extend _) (clean_extend _)) ?_
  intro v s h
  cases s <;> simp [T,h]

@[simp] theorem F_sub (j : Fin r.l) (i : Bool) (x y : R.Sources r) :
    R.F r j i (x-y) = R.F r j i x - R.F r j i y := by
  refine vec_ext (clean_extend _) (clean_sub (clean_extend _) (clean_extend _)) ?_
  intro v s h
  cases s with
  | root => by_cases e : i = r.dir <;> simp [F,h,e]
  | tail b d =>
    by_cases z : b = i
    · subst b
      by_cases e : i = r.dir
      · subst i; simp [F,h]
      · cases d <;> simp [F,h,e]
    · simp [F,h,z]

@[simp] theorem D_zero (i : Bool) : R.D i 0 = 0 := by
  simpa only [sub_self] using D_sub i (0 : R.Vec) 0

@[simp] theorem T_zero (j : Fin r.l) : R.T r j 0 = 0 := by
  simpa only [sub_self] using T_sub j (0 : R.Sources r) 0

@[simp] theorem F_zero (j : Fin r.l) (i : Bool) : R.F r j i 0 = 0 := by
  simpa only [sub_self] using F_sub j i (0 : R.Sources r) 0

@[simp] theorem D_root (i : Bool) (x : R.Vec) (v : R.V) :
    R.get (R.D i x) v .root = 0 := by simp [D]

theorem D_at (x : R.Vec) (h : R.valid v (.tail i d)) :
    R.get (R.D i x) v (.tail i d) = R.get x v (atDepth i d) := by simp [D,h]

theorem D_side (x : R.Vec) (v : R.V) (h : b ≠ i) (d : ℕ) :
    R.get (R.D i x) v (.tail b d) = 0 := by simp [D,h]

theorem D_support (x : R.Vec) (i : Bool) : R.Supported (R.side i) (R.D i x) := by
  refine support_iff.mpr ⟨clean_extend _,?_⟩
  intro v s h
  cases s with
  | root => exact D_root _ _ _
  | tail b d => exact D_side _ _ h _

@[simp] theorem T_root (j : Fin r.l) (x : R.Sources r) (v : R.V) :
    R.get (R.T r j x) v .root = R.portBit r j x v .root := by simp [T,valid]

@[simp] theorem T_tail (j : Fin r.l) (x : R.Sources r) (v : R.V) (i : Bool) (d : ℕ) :
    R.get (R.T r j x) v (.tail i d) = 0 := by simp [T]

theorem F_side (j : Fin r.l) (x : R.Sources r) (v : R.V) (h : b ≠ i) (d : ℕ) :
    R.get (R.F r j i x) v (.tail b d) = 0 := by simp [F,h]

theorem F_pop_root (j : Fin r.l) (x : R.Sources r) (v : R.V) :
    R.get (R.F r j r.dir x) v .root = R.portBit r j x v (.tail r.dir 0) := by simp [F,valid]

theorem F_pop_tail (j : Fin r.l) (x : R.Sources r) (h : R.valid v (.tail r.dir d)) :
    R.get (R.F r j r.dir x) v (.tail r.dir d) = R.portBit r j x v (.tail r.dir (d+1)) := by
  simp [F,h]

theorem F_push_root (j : Fin r.l) (x : R.Sources r) (v : R.V) :
    R.get (R.F r j (!r.dir) x) v .root = 0 := by simp [F]

theorem F_push_one (j : Fin r.l) (x : R.Sources r) (v : R.V) :
    R.get (R.F r j (!r.dir) x) v (.tail (!r.dir) 0) = 0 := by simp [F]

theorem F_push_tail (j : Fin r.l) (x : R.Sources r)
    (h : R.valid v (.tail (!r.dir) (d+1))) :
    R.get (R.F r j (!r.dir) x) v (.tail (!r.dir) (d+1)) =
      R.portBit r j x v (.tail (!r.dir) d) := by simp [F,h]

end Amplify.Fixed.Impl.Routes
