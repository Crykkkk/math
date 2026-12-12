import Amplify.ModelOps

/-! How one live instruction transports coordinate supports and addresses. -/
noncomputable section
namespace Amplify.Model
open Classical
variable {Q A : Type} {τ : Tape Q A} {r : Guard Q A} {a : Act Q A}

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

theorem pop_valid (hv : Live τ r a) {p : Path} (hr : ForRule τ r.1 r.2 p.length)
    {j : Bool} {d : ℕ} (h : τ.valid (j::p) (.tail a.s d)) :
    τ.valid p (.tail a.s (d+1)) := by
  simp [Tape.valid, hv.pop _ hr] at h
  simp [Tape.valid]; omega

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

end Amplify.Model
