import Amplify.ModelShift

/-! The four transport identities used at the two boundaries and along tails. -/
noncomputable section
namespace Amplify.Model
open Classical
variable {Q A : Type} {τ : Tape Q A} {r : Guard Q A} {a : Act Q A} {x : Pair τ}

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

end Amplify.Model
