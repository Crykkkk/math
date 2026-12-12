import Amplify.RankBase
import Amplify.Base

/-!
A finite execution tree over an arbitrary field, with paths stored in reverse chronological
order. Each vertex has a head coordinate and one additional coordinate per
positive stack depth. A stack of length n has depths 0 through n inclusive,
where depth n carries the bottom symbol.
-/
noncomputable section

namespace Amplify.Rank.Tree
open Classical


abbrev Path := List Bool

inductive Slot where
  | root
  | tail (side : Bool) (prior : ℕ)
  deriving DecidableEq

def atDepth (i : Bool) : ℕ → Slot
  | 0 => .root
  | n+1 => .tail i n

structure Tape (K Q A : Type) where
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

variable {Q A K : Type}

def Tape.valid (τ : Tape K Q A) (p : Path) : Slot → Prop
  | .root => p.length ≤ τ.last
  | .tail i d => p.length ≤ τ.last ∧ d < (τ.stk p.length i).length

def Tape.keys (τ : Tape K Q A) : Finset (Path × Slot) :=
  (paths τ.last).biUnion fun p =>
    insert (p, .root) (Finset.univ.biUnion fun i : Bool =>
      (Finset.range (τ.stk p.length i).length).image fun d => (p, .tail i d))

@[simp] theorem Tape.mem_keys (τ : Tape K Q A) (p : Path) (s : Slot) :
    (p,s) ∈ τ.keys ↔ τ.valid p s := by
  cases s with
  | root => simp [Tape.keys, Tape.valid]
  | tail i d => cases i <;> simp [Tape.keys, Tape.valid]

abbrev Vec (τ : Tape K Q A) := ↥τ.keys → K
abbrev Pair (τ : Tape K Q A) := Bool → Vec τ

variable [Field K] {τ : Tape K Q A}

def build (f : Path → Slot → K) : Vec τ := fun k => f k.val.1 k.val.2

def get (x : Vec τ) (p : Path) (s : Slot) : K :=
  if h : (p,s) ∈ τ.keys then x ⟨(p,s), h⟩ else 0

theorem get_invalid (x : Vec τ) {p : Path} {s : Slot} (h : ¬ τ.valid p s) :
    get x p s = 0 := by simp [get, h]

@[simp] theorem get_build (τ : Tape K Q A) (f : Path → Slot → K) (p : Path) (s : Slot) :
    get (build (τ := τ) f) p s = if τ.valid p s then f p s else 0 := by
  simp [get, build]

@[simp] theorem get_zero (τ : Tape K Q A) (p : Path) (s : Slot) :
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

def State (τ : Tape K Q A) (q : Q) (p : Path) (s : Slot) : Prop :=
  s = .root ∧ τ.state p.length = q

def Digit (τ : Tape K Q A) (i : Bool) (a : Option A) (p : Path) : Slot → Prop
  | .root => (τ.stk p.length i)[0]? = a
  | .tail k d => k = i ∧ (τ.stk p.length i)[d+1]? = a

def Tail (i : Bool) (_p : Path) : Slot → Prop
  | .root => False
  | .tail k _ => k = i

def ForRule (τ : Tape K Q A) (q : Q) (a : Bool → Option A) (n : ℕ) : Prop :=
  τ.state n = q ∧ ∀ i, (τ.stk n i)[0]? = a i

def Enabled (τ : Tape K Q A) (q : Q) (a : Bool → Option A) (p : Path) (s : Slot) :=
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

end Amplify.Rank.Tree


/-!
The read-head shifts and two injection maps. All operations are written on
coordinate functions, indexing a child of p by j :: p. An enabled instruction
on the tape fixes both the target stack lengths and the symbols they carry.
-/
noncomputable section
namespace Amplify.Rank.Tree
open Classical
variable {Q A K : Type} [Field K] {τ : Tape K Q A} {r : Guard Q A} {a : Act Q A}

def tape (K : Type) (M : Machine Q A) (N : ℕ) : Tape K Q A :=
  ⟨N, fun t => (M.run t).q, fun t => (M.run t).stack⟩

structure Live (τ : Tape K Q A) (r : Guard Q A) (a : Act Q A) : Prop where
  before : ∀ t, t ≤ τ.last → ForRule τ r.1 r.2 t → t < τ.last
  nextq : ∀ t, ForRule τ r.1 r.2 t → τ.state (t+1) = a.q
  pop : ∀ t, ForRule τ r.1 r.2 t → τ.stk (t+1) a.s = (τ.stk t a.s).tail
  push : ∀ t, ForRule τ r.1 r.2 t → τ.stk (t+1) (!a.s) = a.b :: τ.stk t (!a.s)

omit [Field K] in
theorem live_tape {M : Machine Q A} {N : ℕ}
    (done : M.action (M.run N).guard = none) (act : M.action r = some a) :
    Live (tape K M N) r a := by
  have step (t : ℕ) (h : ForRule (tape K M N) r.1 r.2 t) :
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

end Amplify.Rank.Tree


/-! How one live instruction transports coordinate supports and addresses. -/
noncomputable section
namespace Amplify.Rank.Tree
open Classical
variable {Q A K : Type} [Field K] {τ : Tape K Q A} {r : Guard Q A} {a : Act Q A}

omit [Field K] in
theorem prev_valid {p : Path} {i : Bool} {d : ℕ} (h : τ.valid p (.tail i d)) :
    τ.valid p (atDepth i d) := by
  cases d with
  | zero => exact h.1
  | succ d => exact ⟨h.1, Nat.lt_of_succ_lt h.2⟩

theorem D_at (x : Vec τ) {p : Path} {i : Bool} {d : ℕ} (h : τ.valid p (.tail i d)) :
    get (D i x) p (.tail i d) = get x p (atDepth i d) := by simp [h]

theorem F_nil (r : Guard Q A) (a : Act Q A) (i : Bool) (x : Pair τ) (s : Slot) :
    get (F r a i x) [] s = 0 := by simp [F]

theorem F_off (a : Act Q A) (i : Bool) (x : Pair τ) (s : Slot)
    (j : Bool) {p : Path} (h : ¬ ForRule τ r.1 r.2 p.length) :
    get (F r a i x) (j::p) s = 0 := by simp [F, h]

theorem F_side (r : Guard Q A) (a : Act Q A) (x : Pair τ) (p : Path)
    {i k : Bool} (ne : k ≠ i) (d : ℕ) :
    get (F r a i x) p (.tail k d) = 0 := by
  cases p <;> cases d <;> simp [F, ne]

theorem F_push_root (r : Guard Q A) (a : Act Q A) (x : Pair τ) (p : Path) :
    get (F r a (!a.s) x) p .root = 0 := by cases p <;> simp [F]

theorem F_push_one (r : Guard Q A) (a : Act Q A) (x : Pair τ) (p : Path) :
    get (F r a (!a.s) x) p (.tail (!a.s) 0) = 0 := by cases p <;> simp [F]

omit [Field K] in
theorem pop_valid (hv : Live τ r a) {p : Path} (hr : ForRule τ r.1 r.2 p.length)
    {j : Bool} {d : ℕ} (h : τ.valid (j::p) (.tail a.s d)) :
    τ.valid p (.tail a.s (d+1)) := by
  simp [Tape.valid, hv.pop _ hr] at h
  simp [Tape.valid]; omega

omit [Field K] in
theorem push_valid (hv : Live τ r a) {p : Path} (hr : ForRule τ r.1 r.2 p.length)
    {j : Bool} {d : ℕ} (h : τ.valid (j::p) (.tail (!a.s) (d+1))) :
    τ.valid p (.tail (!a.s) d) := by
  simp [Tape.valid, hv.push _ hr] at h
  simp [Tape.valid]; omega

theorem F_pop (hv : Live τ r a) (x : Pair τ) (j : Bool) {p : Path}
    (hr : ForRule τ r.1 r.2 p.length) (hb : p.length < τ.last) (d : ℕ) :
    get (F r a a.s x) (j::p) (atDepth a.s d) = get (x j) p (.tail a.s d) := by
  cases d with
  | zero => simp [atDepth, F, Tape.valid, hr, Nat.succ_le_iff, hb]
  | succ d =>
    by_cases h : τ.valid (j::p) (.tail a.s d)
    · simp [atDepth, F, hr, h]
    · have n : ¬ τ.valid p (.tail a.s (d+1)) := by
        simp [Tape.valid, hv.pop _ hr] at h
        simp [Tape.valid]; omega
      exact (get_invalid _ h).trans (get_invalid _ n).symm

theorem F_push (hv : Live τ r a) (x : Pair τ) (j : Bool) {p : Path}
    (hr : ForRule τ r.1 r.2 p.length) (hb : p.length < τ.last) (d : ℕ) :
    get (F r a (!a.s) x) (j::p) (.tail (!a.s) (d+1)) =
      get (x j) p (.tail (!a.s) d) := by
  by_cases h : τ.valid (j::p) (.tail (!a.s) (d+1))
  · simp [F, hr, h]
  · have n : ¬ τ.valid p (.tail (!a.s) d) := by
      simp [Tape.valid, hv.push _ hr] at h
      simp [Tape.valid]; omega
    exact (get_invalid _ h).trans (get_invalid _ n).symm

variable {x : Pair τ}

theorem T_support (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j))
    (P : Path → Slot → Prop)
    (hp : ∀ j p, ForRule τ r.1 r.2 p.length → P (j::p) .root) :
    Supports P (T x) := by
  intro p s hs
  cases p with
  | nil => simp
  | cons j p =>
    cases s with
    | tail => simp
    | root =>
      have n : ¬ Enabled τ r.1 r.2 p .root := fun e => hs (hp j p e.2)
      simp [h j p .root n]

theorem T_state (hv : Live τ r a) (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j)) :
    Supports (State τ a.q) (T x) := by
  apply T_support h
  intro j p hr
  exact ⟨rfl, hv.nextq _ hr⟩

theorem T_top (hv : Live τ r a) (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j)) :
    Supports (Digit τ (!a.s) (some a.b)) (T x) := by
  apply T_support h
  intro j p hr
  simp [Digit, hv.push _ hr]

theorem T_empty (hv : Live τ r a) (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j))
    (e : r.2 a.s = none) : Supports (Digit τ a.s none) (T x) := by
  apply T_support h
  intro j p hr
  have eq := (hr.2 a.s).trans e
  simp [Digit, hv.pop _ hr]
  cases st : τ.stk p.length a.s <;> simp [st] at *

theorem DT_top (hv : Live τ r a) (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j)) :
    Supports (Digit τ (!a.s) (r.2 (!a.s))) (D (!a.s) (T x)) := by
  intro p s e
  cases s with
  | root => simp
  | tail k d =>
    by_cases ne : k ≠ (!a.s)
    · simp [ne]
    · obtain rfl := not_ne_iff.mp ne
      cases d with
      | succ d => simp [atDepth]
      | zero =>
        cases p with
        | nil => simp [atDepth]
        | cons j p =>
          have n : ¬ Enabled τ r.1 r.2 p .root := by
            intro hr
            apply e
            simp [Digit, hv.push _ hr.2, hr.2.2]
          simp [atDepth, h j p .root n]

end Amplify.Rank.Tree


/-! The four transport identities used at the two boundaries and along tails. -/
noncomputable section
namespace Amplify.Rank.Tree
open Classical
variable {Q A K : Type} [Field K] {τ : Tape K Q A} {r : Guard Q A} {a : Act Q A} {x : Pair τ}

omit [Field K] in
theorem parent_before {p : Path} {s : Slot} {j : Bool}
    (h : τ.valid (j::p) s) : p.length < τ.last := by
  cases s with
  | root => exact h
  | tail => exact h.1

theorem F_digit (hv : Live τ r a) {i : Bool} {b : Option A}
    (hd : ∀ j, Supports (Digit τ i b) (x j)) :
    Supports (Digit τ i b) (F r a i x) := by
  intro path slot hn
  by_cases ok : τ.valid path slot
  case neg => exact get_invalid _ ok
  cases path with
  | nil => exact F_nil _ _ _ _ _
  | cons j p =>
    by_cases hr : ForRule τ r.1 r.2 p.length
    case neg => exact F_off _ _ _ _ _ hr
    have hb := parent_before ok
    by_cases side : i = a.s
    · subst i
      cases slot with
      | root =>
        refine (F_pop hv x j hr hb 0).trans (hd j p _ ?_)
        simp [Digit, hv.pop _ hr] at hn
        simpa [Digit] using hn
      | tail k d =>
        by_cases e : k = a.s
        case neg => exact F_side r a x _ e _
        subst k
        refine (F_pop hv x j hr hb (d+1)).trans (hd j p _ ?_)
        simp [Digit, hv.pop _ hr] at hn
        simpa [Digit] using hn
    · have ee := Bool.eq_not_of_ne side
      subst i
      cases slot with
      | root => exact F_push_root _ _ _ _
      | tail k d =>
        by_cases e : k = (!a.s)
        case neg => exact F_side r a x _ e _
        subst k
        cases d with
        | zero => exact F_push_one _ _ _ _
        | succ d =>
          refine (F_push hv x j hr hb d).trans (hd j p _ ?_)
          simp [Digit, hv.push _ hr] at hn
          simpa [Digit] using hn

theorem F_shift (hv : Live τ r a) {i : Bool}
    (hl : ∀ j, Supports (Tail i) (x j)) :
    D i (F r a i x) = F r a i (ds i x) := by
  apply vec_ext
  intro path s ok
  cases path with
  | nil =>
    cases s with
    | root => simp [F_nil]
    | tail k d => simp [F_nil]
  | cons j p =>
    by_cases hr : ForRule τ r.1 r.2 p.length
    case neg =>
      cases s with
      | root => simp [F_off _ _ _ _ _ hr]
      | tail k d => simp [F_off _ _ _ _ _ hr]
    have hb := parent_before ok
    by_cases side : i = a.s
    · subst i
      cases s with
      | root =>
        refine (get_D_root _ _ _).trans ((F_pop hv (ds a.s x) j hr hb 0).trans ?_).symm
        simp [ds, atDepth, (hl j).root_zero]
      | tail k d =>
        by_cases e : k = a.s
        case neg => simp [e, F_side r a _ _ e]
        subst k
        rw [D_at _ ok, F_pop hv _ j hr hb d]
        exact ((F_pop hv (ds a.s x) j hr hb (d+1)).trans
          (D_at (x j) (pop_valid hv hr ok))).symm
    · have ee := Bool.eq_not_of_ne side
      subst i
      cases s with
      | root => simp [F_push_root]
      | tail k d =>
        by_cases e : k = (!a.s)
        case neg => simp [e, F_side r a _ _ e]
        subst k
        rw [D_at _ ok]
        cases d with
        | zero => simp [atDepth, F_push_root, F_push_one]
        | succ d =>
          rw [F_push hv _ j hr hb d]
          change _ = get (D _ (x j)) _ _
          rw [D_at _ (push_valid hv hr ok)]
          cases d with
          | zero => simp [atDepth, F_push_one, (hl j).root_zero]
          | succ d => exact F_push hv x j hr hb d

theorem F_pop_shift (hv : Live τ r a)
    (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j)) (e : r.2 a.s ≠ none) :
    T x = F r a a.s (ds a.s x) := by
  apply vec_ext
  intro path s ok
  cases path with
  | nil => simp [F_nil]
  | cons j p =>
    by_cases hr : ForRule τ r.1 r.2 p.length
    case neg =>
      have n : ¬ Enabled τ r.1 r.2 p .root := fun g => hr g.2
      cases s <;> simp [F_off _ _ _ _ _ hr, h j p .root n]
    have hb := parent_before ok
    cases s with
    | root =>
      have old : τ.valid p (.tail a.s 0) := by
        refine ⟨hb.le, ?_⟩
        have nz := hr.2 a.s
        by_contra bad
        apply e
        rw [← nz]
        exact List.getElem?_eq_none (Nat.le_of_not_lt bad)
      refine ((F_pop hv (ds a.s x) j hr hb 0).trans ?_).symm
      change get (D _ (x j)) _ _ = _
      rw [D_at _ old]
      simp [hb, atDepth]
    | tail k d =>
      by_cases eq : k = a.s
      case neg => simp [F_side r a _ _ eq]
      subst k
      refine ((F_pop hv (ds a.s x) j hr hb (d+1)).trans ?_).symm
      change get (D _ (x j)) _ _ = _
      rw [D_at _ (pop_valid hv hr ok)]
      rw [get_T_tail]
      exact h j p (.tail a.s d) (by simp [Enabled])

theorem F_push_shift (hv : Live τ r a)
    (h : ∀ j, Supports (Enabled τ r.1 r.2) (x j)) :
    D (!a.s) (D (!a.s) (T x)) = F r a (!a.s) (ds (!a.s) x) := by
  apply vec_ext
  intro path s ok
  cases s with
  | root => simp [F_push_root]
  | tail k d =>
    by_cases eq : k = (!a.s)
    case neg => simp [eq, F_side r a _ _ eq]
    subst k
    rw [D_at _ ok]
    cases d with
    | zero => simp [atDepth, F_push_one]
    | succ d =>
      change get (D _ _) _ (.tail (!a.s) d) = _
      rw [D_at _ (prev_valid ok)]
      cases path with
      | nil => simp [F_nil]
      | cons j p =>
        by_cases hr : ForRule τ r.1 r.2 p.length
        case neg =>
          have n : ¬ Enabled τ r.1 r.2 p .root := fun g => hr g.2
          cases d <;> simp [atDepth, F_off _ _ _ _ _ hr, h j p .root n]
        have hb := parent_before ok
        rw [F_push hv _ j hr hb d]
        change _ = get (D _ (x j)) _ _
        rw [D_at _ (push_valid hv hr ok)]
        cases d with
        | zero => simp [atDepth, hb]
        | succ d =>
          simp only [atDepth, get_T_tail]
          exact (h j p (.tail (!a.s) d) (by simp [Enabled])).symm

end Amplify.Rank.Tree

