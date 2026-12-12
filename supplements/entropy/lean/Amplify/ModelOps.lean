import Amplify.ModelVector
import Amplify.Machine

/-!
The read-head shifts and two injection maps. All operations are written on
coordinate functions, indexing a child of p by j :: p. An enabled instruction
on the tape fixes both the target stack lengths and the symbols they carry.
-/
noncomputable section
namespace Amplify.Model
open Classical
variable {Q A : Type} {τ : Tape Q A} {r : Guard Q A} {a : Act Q A}

def tape (M : Machine Q A) (N : ℕ) : Tape Q A :=
  ⟨N, fun t => (M.run t).q, fun t => (M.run t).stack⟩

structure Live (τ : Tape Q A) (r : Guard Q A) (a : Act Q A) : Prop where
  before : ∀ t, t ≤ τ.last → ForRule τ r.1 r.2 t → t < τ.last
  nextq : ∀ t, ForRule τ r.1 r.2 t → τ.state (t+1) = a.q
  pop : ∀ t, ForRule τ r.1 r.2 t → τ.stk (t+1) a.s = (τ.stk t a.s).tail
  push : ∀ t, ForRule τ r.1 r.2 t → τ.stk (t+1) (!a.s) = a.b :: τ.stk t (!a.s)

theorem live_tape {M : Machine Q A} {N : ℕ}
    (done : M.action (M.run N).guard = none) (act : M.action r = some a) :
    Live (tape M N) r a := by
  have step (t : ℕ) (h : ForRule (tape M N) r.1 r.2 t) :
      M.action (M.run t).guard = some a := by
    have e : (M.run t).guard = r := by
      apply Prod.ext
      · exact h.1
      · funext i
        simpa [Config.guard, Config.top, List.head?_eq_getElem?, tape] using h.2 i
    rw [e, act]
  constructor
  · intro t ht hr
    have ht' : t ≤ N := ht
    rcases ht'.eq_or_lt with eq|lt
    · subst t
      have := step N hr
      rw [done] at this
      contradiction
    · exact lt
  · intro t hr
    change (M.run (t+1)).q = _
    rw [M.run_step t a (step t hr)]
    rfl
  · intro t hr
    simp [tape, M.run_step t a (step t hr), Config.move]
  · intro t hr
    simp [tape, M.run_step t a (step t hr), Config.move]

def D (i : Bool) (x : Vec τ) : Vec τ := build fun p s =>
  match s with
  | .root => 0
  | .tail k d => if k = i then get x p (atDepth i d) else 0

def ds (i : Bool) (x : Pair τ) : Pair τ := fun j => D i (x j)

def T (x : Pair τ) : Vec τ := build fun p s =>
  match p,s with
  | j::w, .root => get (x j) w .root
  | _,_ => 0

def F (r : Guard Q A) (a : Act Q A) (i : Bool) (x : Pair τ) : Vec τ :=
  build fun path s =>
    match path with
    | [] => 0
    | j :: p =>
      if ForRule τ r.1 r.2 p.length then
        if i = a.s then
          match s with
          | .root => get (x j) p (.tail i 0)
          | .tail k d => if k = i then get (x j) p (.tail i (d+1)) else 0
        else
          match s with
          | .root => 0
          | .tail _ 0 => 0
          | .tail k (d+1) => if k = i then get (x j) p (.tail i d) else 0
      else 0

@[simp] theorem get_D_root (i : Bool) (x : Vec τ) (p : Path) :
    get (D i x) p .root = 0 := by simp [D]

@[simp] theorem get_D_tail (i k : Bool) (x : Vec τ) (p : Path) (d : ℕ) :
    get (D i x) p (.tail k d) =
      if τ.valid p (.tail k d) then
        if k = i then get x p (atDepth i d) else 0
      else 0 := by simp [D]

@[simp] theorem get_T_nil (x : Pair τ) (s : Slot) : get (T x) [] s = 0 := by
  simp [T]

@[simp] theorem get_T_cons (x : Pair τ) (j : Bool) (p : Path) :
    get (T x) (j::p) .root = if p.length < τ.last then get (x j) p .root else 0 := by
  simp [T, Tape.valid, Nat.succ_le_iff]

@[simp] theorem get_T_tail (x : Pair τ) (p : Path) (i : Bool) (d : ℕ) :
    get (T x) p (.tail i d) = 0 := by cases p <;> simp [T]

@[simp] theorem hide_sub (P : Path → Slot → Prop) (x y : Vec τ) :
    hide P (x-y) = hide P x - hide P y := by
  apply vec_ext
  intro p s _
  by_cases h : P p s <;> simp [h]

@[simp] theorem D_sub (i : Bool) (x y : Vec τ) : D i (x-y) = D i x - D i y := by
  apply vec_ext
  intro p s h
  cases s with
  | root => simp
  | tail k d =>
    by_cases e : k = i
    · subst k; simp [h]
    · simp [e]

@[simp] theorem T_sub (x y : Pair τ) : T (x-y) = T x - T y := by
  apply vec_ext
  intro p s _
  cases p with
  | nil => simp
  | cons j p =>
    cases s with
    | root => by_cases h : p.length < τ.last <;> simp [h]
    | tail => simp

@[simp] theorem F_sub (r : Guard Q A) (a : Act Q A) (i : Bool) (x y : Pair τ) :
    F r a i (x-y) = F r a i x - F r a i y := by
  apply vec_ext
  intro p s h
  cases p with
  | nil => simp [F]
  | cons j p =>
    cases s with
    | root => simp [F, h]; split_ifs <;> simp
    | tail k d =>
      cases d <;> simp [F, h] at * <;> split_ifs <;> simp

theorem D_supported (i : Bool) (x : Vec τ) : Supports (Tail i) (D i x) := by
  intro p s h
  cases s with
  | root => simp
  | tail k d =>
    have ne : k ≠ i := h
    simp [ne]

theorem T_inj (hv : Live τ r a) {x : Pair τ}
    (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j)) (e : T x = 0) : x = 0 := by
  funext j
  apply vec_ext
  intro p s valid
  by_cases active : Enabled τ r.1 r.2 p s
  · obtain ⟨rfl, act⟩ := active
    have b := hv.before p.length valid act
    have z := congrArg (fun v => get v (j::p) .root) e
    simpa [b] using z
  · simpa using h j p s active

end Amplify.Model
