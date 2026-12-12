import Amplify.UMPVec

/-! All slots share the same inverse routing lookup. Every transform is linear over the chosen field. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
variable (R : PartialRoutes τ) (r : I)

def portBit (j : Fin (τ.rule r).l) (x : R.Sources K r) (v : R.V) (s : Slot) : K :=
  if h : ∃ p, R.assign r p = (j,v) then R.get (x h.choose.val.1) h.choose.val.2 s else 0

def D (i : Bool) (x : R.Vec K) : R.Vec K :=
  R.extend fun v s => match s with
  | .root => 0
  | .tail b d => if b = i then R.get x v (atDepth i d) else 0

def T (j : Fin (τ.rule r).l) (x : R.Sources K r) : R.Vec K :=
  R.extend fun v s => match s with
  | .root => R.portBit r j x v .root
  | .tail _ _ => 0

inductive Shift where
  | pop | push | stay
  deriving DecidableEq

def shift {τ : Table Q A I} (r : I) (i : Bool) := if (τ.rule r).moving then
  (if i = (τ.rule r).dir then Shift.pop else Shift.push) else Shift.stay

def F (j : Fin (τ.rule r).l) (i : Bool) (x : R.Sources K r) : R.Vec K :=
  R.extend fun v s => match s with
  | .root => if shift (τ:=τ) r i = .pop then R.portBit r j x v (.tail i 0) else 0
  | .tail b d => if b = i then
      match shift (τ:=τ) r i with
      | .pop => R.portBit r j x v (.tail i (d+1))
      | .push => match d with
        | 0 => 0
        | t+1 => R.portBit r j x v (.tail i t)
      | .stay => R.portBit r j x v (.tail i d)
    else 0

def Ds (i : Bool) (x : R.Sources K r) : R.Sources K r := fun b => R.D i (x b)

variable {R r} {j : Fin (τ.rule r).l} {v : R.V} {p : R.Active r}
    {x y : R.Sources K r} {i b : Bool} {d : ℕ}

theorem port_hit (e : R.assign r p = (j,v)) (x : R.Sources K r) (s : Slot) :
    R.portBit r j x v s = R.get (x p.val.1) p.val.2 s := by
  have h : ∃ q, R.assign r q = (j,v) := ⟨p,e⟩
  have eq := (R.assign r).injective (h.choose_spec.trans e.symm)
  rw [portBit,dif_pos h,eq]

theorem port_miss (e : ¬ ∃ q, R.assign r q = (j,v)) (x : R.Sources K r) (s : Slot) :
    R.portBit r j x v s = 0 := dif_neg e

theorem port_step (e : R.assign r p = (j,v)) :
    (τ.rule r).reaches (R.loc p.val.2) (R.loc v) j := by
  simpa [e] using R.step r p

@[simp] theorem port_sub (j : Fin (τ.rule r).l) (x y : R.Sources K r) (v : R.V) (s : Slot) :
    R.portBit r j (x-y) v s = R.portBit r j x v s - R.portBit r j y v s := by
  unfold portBit
  split <;> simp

@[simp] theorem D_sub (i : Bool) (x y : R.Vec K) :
    R.D i (x-y) = R.D i x - R.D i y := by
  refine vec_ext ?_
  intro v s h
  cases s with
  | root => simp [D,h]
  | tail b d =>
    by_cases e : b = i
    · subst b; simp [D,h]
    · simp [D,h,e]

@[simp] theorem T_sub (j : Fin (τ.rule r).l) (x y : R.Sources K r) :
    R.T r j (x-y) = R.T r j x - R.T r j y := by
  refine vec_ext ?_
  intro v s h
  cases s <;> simp [T,h]

@[simp] theorem F_sub (j : Fin (τ.rule r).l) (i : Bool) (x y : R.Sources K r) :
    R.F r j i (x-y) = R.F r j i x - R.F r j i y := by
  refine vec_ext ?_
  intro v s h
  cases s with
  | root => cases e : shift (τ:=τ) r i <;> simp [F,h,e]
  | tail b d =>
    by_cases z : b = i
    · subst b
      cases e : shift (τ:=τ) r i <;> cases d <;> simp [F,h,e]
    · simp [F,h,z]

@[simp] theorem port_smul (j : Fin (τ.rule r).l) (k : K) (x : R.Sources K r) (v : R.V) (s : Slot) :
    R.portBit r j (k • x) v s = k • R.portBit r j x v s := by
  unfold portBit
  split <;> simp

@[simp] theorem D_smul (i : Bool) (k : K) (x : R.Vec K) :
    R.D i (k • x) = k • R.D i x := by
  refine vec_ext ?_
  intro v s h
  cases s with
  | root => simp [D,h]
  | tail b d =>
    by_cases e : b = i
    · subst b; simp [D,h]
    · simp [D,h,e]

@[simp] theorem T_smul (j : Fin (τ.rule r).l) (k : K) (x : R.Sources K r) :
    R.T r j (k • x) = k • R.T r j x := by
  refine vec_ext ?_
  intro v s h
  cases s <;> simp [T,h]

@[simp] theorem F_smul (j : Fin (τ.rule r).l) (i : Bool) (k : K) (x : R.Sources K r) :
    R.F r j i (k • x) = k • R.F r j i x := by
  refine vec_ext ?_
  intro v s h
  cases s with
  | root => cases e : shift (τ:=τ) r i <;> simp [F,h,e]
  | tail b d =>
    by_cases z : b = i
    · subst b
      cases e : shift (τ:=τ) r i <;> cases d <;> simp [F,h,e]
    · simp [F,h,z]

@[simp] theorem D_zero (i : Bool) : R.D i (0 : R.Vec K) = 0 := by
  simpa only [sub_self] using D_sub i (0 : R.Vec K) 0

@[simp] theorem T_zero (j : Fin (τ.rule r).l) : R.T r j (0 : R.Sources K r) = 0 := by
  simpa only [sub_self] using T_sub j (0 : R.Sources K r) 0

@[simp] theorem F_zero (j : Fin (τ.rule r).l) (i : Bool) : R.F r j i (0 : R.Sources K r) = 0 := by
  simpa only [sub_self] using F_sub j i (0 : R.Sources K r) 0

@[simp] theorem D_root (i : Bool) (x : R.Vec K) (v : R.V) :
    R.get (R.D i x) v .root = 0 := by simp [D]

theorem D_at (x : R.Vec K) (h : R.valid v (.tail i d)) :
    R.get (R.D i x) v (.tail i d) = R.get x v (atDepth i d) := by simp [D,h]

theorem D_side (x : R.Vec K) (v : R.V) (h : b ≠ i) (d : ℕ) :
    R.get (R.D i x) v (.tail b d) = 0 := by simp [D,h]

theorem D_support (x : R.Vec K) (i : Bool) : R.Supported (R.side i) (R.D i x) := by
  refine support_iff.mpr ?_
  intro v s h
  cases s with
  | root => exact D_root _ _ _
  | tail b d => exact D_side _ _ h _

@[simp] theorem T_root (j : Fin (τ.rule r).l) (x : R.Sources K r) (v : R.V) :
    R.get (R.T r j x) v .root = R.portBit r j x v .root := by simp [T,valid]

@[simp] theorem T_tail (j : Fin (τ.rule r).l) (x : R.Sources K r) (v : R.V) (i : Bool) (d : ℕ) :
    R.get (R.T r j x) v (.tail i d) = 0 := by simp [T]

theorem F_side (j : Fin (τ.rule r).l) (x : R.Sources K r) (v : R.V) (h : b ≠ i) (d : ℕ) :
    R.get (R.F r j i x) v (.tail b d) = 0 := by simp [F,h]

theorem shift_pop (hp : (τ.rule r).pop = true) : shift (τ:=τ) r (τ.rule r).dir = .pop := by
  simp [shift, Rule.moving, hp]
theorem shift_push (hp : (τ.rule r).push = true) : shift (τ:=τ) r (!(τ.rule r).dir) = .push := by
  simp [shift, Rule.moving, hp]
theorem shift_stay (hs : (τ.rule r).moving = false) : shift (τ:=τ) r true = .stay := by
  simp [shift, hs]

theorem F_pop_root (hp : (τ.rule r).pop = true) (j : Fin (τ.rule r).l) (x : R.Sources K r) (v : R.V) :
    R.get (R.F r j (τ.rule r).dir x) v .root = R.portBit r j x v (.tail (τ.rule r).dir 0) := by
  simp [F,valid,shift_pop hp]

theorem F_pop_tail (hp : (τ.rule r).pop = true) (j : Fin (τ.rule r).l) (x : R.Sources K r)
    (h : R.valid v (.tail (τ.rule r).dir d)) :
    R.get (R.F r j (τ.rule r).dir x) v (.tail (τ.rule r).dir d) =
      R.portBit r j x v (.tail (τ.rule r).dir (d+1)) := by
  simp [F,h,shift_pop hp]

theorem F_push_root (hp : (τ.rule r).push = true) (j : Fin (τ.rule r).l) (x : R.Sources K r) (v : R.V) :
    R.get (R.F r j (!(τ.rule r).dir) x) v .root = 0 := by simp [F,shift_push hp]

theorem F_push_one (hp : (τ.rule r).push = true) (j : Fin (τ.rule r).l) (x : R.Sources K r) (v : R.V) :
    R.get (R.F r j (!(τ.rule r).dir) x) v (.tail (!(τ.rule r).dir) 0) = 0 := by simp [F,shift_push hp]

theorem F_push_tail (hp : (τ.rule r).push = true) (j : Fin (τ.rule r).l) (x : R.Sources K r)
    (h : R.valid v (.tail (!(τ.rule r).dir) (d+1))) :
    R.get (R.F r j (!(τ.rule r).dir) x) v (.tail (!(τ.rule r).dir) (d+1)) =
      R.portBit r j x v (.tail (!(τ.rule r).dir) d) := by simp [F,h,shift_push hp]

theorem F_stay_root (hs : (τ.rule r).moving = false) (j : Fin (τ.rule r).l)
    (x : R.Sources K r) (v : R.V) :
    R.get (R.F r j true x) v .root = 0 := by simp [F,shift_stay hs]

theorem F_stay_tail (hs : (τ.rule r).moving = false) (j : Fin (τ.rule r).l) (x : R.Sources K r)
    (h : R.valid v (.tail true d)) :
    R.get (R.F r j true x) v (.tail true d) =
      R.portBit r j x v (.tail true d) := by simp [F,h,shift_stay hs]

end Amplify.U.PartialRoutes

