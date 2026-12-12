import Amplify.Base

/-!
A finite execution tree over GF(2), with paths stored in reverse chronological
order. Each vertex has a head coordinate and one additional coordinate per
positive stack depth. A stack of length n has depths 0 through n inclusive,
where depth n carries the bottom symbol.
-/
noncomputable section

namespace Amplify.Model
open Classical

abbrev Bit := Fin 2
abbrev Path := List Bool

inductive Slot where
  | root
  | tail (side : Bool) (prior : ℕ)
  deriving DecidableEq

def atDepth (i : Bool) : ℕ → Slot
  | 0 => .root
  | n+1 => .tail i n

structure Tape (Q A : Type) where
  last : ℕ
  state : ℕ → Q
  stk : ℕ → Bool → List A

def paths : ℕ → Finset Path
  | 0 => {[]}
  | n+1 => insert [] (((paths n).image (List.cons false)) ∪
                         ((paths n).image (List.cons true)))

@[simp] theorem mem_paths (p : Path) (n : ℕ) : p ∈ paths n ↔ p.length ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [paths]
  | succ n ih =>
    cases p with
    | nil => simp [paths]
    | cons b p => cases b <;> simp [paths, ih]

variable {Q A : Type}

def Tape.valid (τ : Tape Q A) (p : Path) : Slot → Prop
  | .root => p.length ≤ τ.last
  | .tail i d => p.length ≤ τ.last ∧ d < (τ.stk p.length i).length

def Tape.keys (τ : Tape Q A) : Finset (Path × Slot) :=
  (paths τ.last).biUnion fun p =>
    insert (p, .root) (Finset.univ.biUnion fun i : Bool =>
      (Finset.range (τ.stk p.length i).length).image fun d => (p, .tail i d))

@[simp] theorem Tape.mem_keys (τ : Tape Q A) (p : Path) (s : Slot) :
    (p,s) ∈ τ.keys ↔ τ.valid p s := by
  cases s with
  | root => simp [Tape.keys, Tape.valid]
  | tail i d => cases i <;> simp [Tape.keys, Tape.valid]

abbrev Vec (τ : Tape Q A) := ↥τ.keys → Bit
abbrev Pair (τ : Tape Q A) := Bool → Vec τ

variable {τ : Tape Q A}

def build (f : Path → Slot → Bit) : Vec τ := fun k => f k.val.1 k.val.2

def get (x : Vec τ) (p : Path) (s : Slot) : Bit :=
  if h : (p,s) ∈ τ.keys then x ⟨(p,s), h⟩ else 0

theorem get_invalid (x : Vec τ) {p : Path} {s : Slot} (h : ¬ τ.valid p s) :
    get x p s = 0 := by simp [get, h]

@[simp] theorem get_build (τ : Tape Q A) (f : Path → Slot → Bit) (p : Path) (s : Slot) :
    get (build (τ := τ) f) p s = if τ.valid p s then f p s else 0 := by
  simp [get, build]

@[simp] theorem get_zero (τ : Tape Q A) (p : Path) (s : Slot) :
    get (0 : Vec τ) p s = 0 := by simp [get]

@[simp] theorem get_sub (x y : Vec τ) (p : Path) (s : Slot) :
    get (x-y) p s = get x p s - get y p s := by
  unfold get
  split <;> simp

theorem vec_ext {x y : Vec τ} (h : ∀ p s, τ.valid p s → get x p s = get y p s) :
    x = y := by
  funext k
  obtain ⟨⟨p,s⟩, hk⟩ := k
  simpa only [get, dif_pos hk] using h p s ((τ.mem_keys p s).mp hk)

def Supports (P : Path → Slot → Prop) (x : Vec τ) :=
  ∀ p s, ¬ P p s → get x p s = 0

def hide (P : Path → Slot → Prop) (x : Vec τ) : Vec τ :=
  build fun p s => if P p s then 0 else get x p s

@[simp] theorem get_hide (P : Path → Slot → Prop) (x : Vec τ) (p : Path) (s : Slot) :
    get (hide P x) p s = if P p s then 0 else get x p s := by
  by_cases h : τ.valid p s
  · simp [hide, h]
  · simp [hide, h, get_invalid x h]

theorem hide_eq_iff (P : Path → Slot → Prop) (x y : Vec τ) :
    hide P x = hide P y ↔ Supports P (x-y) := by
  constructor
  · intro e p s h
    have v := congrArg (fun z => get z p s) e
    simpa [h, sub_eq_zero] using v
  · intro h
    apply vec_ext
    intro p s _
    by_cases b : P p s
    · simp [b]
    · simpa [b, sub_eq_zero] using h p s b

def State (τ : Tape Q A) (q : Q) (p : Path) (s : Slot) : Prop :=
  s = .root ∧ τ.state p.length = q

def Digit (τ : Tape Q A) (i : Bool) (a : Option A) (p : Path) : Slot → Prop
  | .root => (τ.stk p.length i)[0]? = a
  | .tail k d => k = i ∧ (τ.stk p.length i)[d+1]? = a

def Tail (i : Bool) (_p : Path) : Slot → Prop
  | .root => False
  | .tail k _ => k = i

def ForRule (τ : Tape Q A) (q : Q) (a : Bool → Option A) (n : ℕ) : Prop :=
  τ.state n = q ∧ ∀ i, (τ.stk n i)[0]? = a i

def Enabled (τ : Tape Q A) (q : Q) (a : Bool → Option A) (p : Path) (s : Slot) :=
  s = .root ∧ ForRule τ q a p.length

theorem guard_of {x : Vec τ} {q : Q} {a : Bool → Option A}
    (hq : Supports (State τ q) x)
    (ht : ∀ i, Supports (Digit τ i (a i)) x) : Supports (Enabled τ q a) x := by
  intro p s e
  by_cases h : State τ q p s
  · obtain ⟨rfl,hs⟩ := h
    by_contra hne
    apply e
    refine ⟨rfl, hs, fun i => ?_⟩
    by_contra hbad
    exact hne (ht i p .root hbad)
  · exact hq p s h

theorem Supports.root_zero {x : Vec τ} {i : Bool} (h : Supports (Tail i) x) (p : Path) :
    get x p .root = 0 := h p .root (by simp [Tail])

end Amplify.Model
