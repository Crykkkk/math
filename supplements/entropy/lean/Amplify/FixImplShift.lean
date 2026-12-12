import Amplify.FixImplRoot

/-! Digit readouts and ladder identities, including the bottom marker
and the empty-pop case. The ladder identity is restricted to tails. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

variable {R : Routes M a n} {r : Tag M} {j : Fin r.l} {v : R.V} {p : R.Active r}
    {x y : R.Sources r} {i b : Bool} {d : ℕ}

theorem F_pop_digit {b : Option A} (j : Fin r.l)
    (h : ∀ i, R.Supported (R.digit r.dir b) (x i)) :
    R.Supported (R.digit r.dir b) (R.F r j r.dir x) := by
  refine support_iff.mpr ⟨clean_extend _,?_⟩
  intro v s hn
  by_cases hs : R.valid v s
  · cases s with
    | root =>
      rw [F_pop_root]
      by_cases hit : ∃ p, R.assign r p = (j,v)
      · obtain ⟨p,e⟩ := hit
        rw [port_hit e]
        apply outside (h _)
        simpa [digit,(port_step e).2.1,List.head?_eq_getElem?] using hn
      · exact port_miss hit _ _
    | tail t d =>
      by_cases ht : t = r.dir
      · subst t
        rw [F_pop_tail _ _ hs]
        by_cases hit : ∃ p, R.assign r p = (j,v)
        · obtain ⟨p,e⟩ := hit
          rw [port_hit e]
          apply outside (h _)
          simpa [digit,(port_step e).2.1] using hn
        · exact port_miss hit _ _
      · exact F_side _ _ _ ht _
  · exact invalid _ hs

theorem F_push_digit {b : Option A} (j : Fin r.l) (hb : r.both = true)
    (h : ∀ i, R.Supported (R.digit (!r.dir) b) (x i)) :
    R.Supported (R.digit (!r.dir) b) (R.F r j (!r.dir) x) := by
  refine support_iff.mpr ⟨clean_extend _,?_⟩
  intro v s hn
  by_cases hs : R.valid v s
  · cases s with
    | root => exact F_push_root _ _ _
    | tail t d =>
      by_cases ht : t = !r.dir
      · subst t
        cases d with
        | zero => exact F_push_one _ _ _
        | succ d =>
          rw [F_push_tail _ _ hs]
          by_cases hit : ∃ p, R.assign r p = (j,v)
          · obtain ⟨p,e⟩ := hit
            rw [port_hit e]
            apply outside (h _)
            simpa [digit,(port_step e).2.2 hb] using hn
          · exact port_miss hit _ _
      · exact F_side _ _ _ ht _
  · exact invalid _ hs

theorem F_digit {b : Option A} (j : Fin r.l) (use : r.both = true ∨ i = r.dir)
    (h : ∀ u, R.Supported (R.digit i b) (x u)) :
    R.Supported (R.digit i b) (R.F r j i x) := by
  by_cases he : i = r.dir
  · subst i; exact F_pop_digit j h
  · have h' : i = !r.dir := by cases i <;> cases e : r.dir <;> simp_all
    subst i; exact F_push_digit j (use.resolve_right he) h

theorem no_head {y : R.Vec} (h : R.Supported (R.side i) y) (v : R.V) :
    R.get (R.D i y) v (.tail i 0) = 0 := by
  by_cases hs : R.valid v (.tail i 0)
  · rw [D_at _ hs,atDepth,side_root h]
  · exact invalid _ hs

theorem F_pop_at (j : Fin r.l) (x : R.Sources r) (hs : R.valid v (.tail r.dir d)) :
    R.get (R.F r j r.dir x) v (atDepth r.dir d) = R.portBit r j x v (.tail r.dir d) := by
  cases d with
  | zero => exact F_pop_root _ _ _
  | succ d => exact F_pop_tail _ _ (prev_valid hs)

theorem F_pop_shift (j : Fin r.l) (h : ∀ u, R.Supported (R.side r.dir) (x u)) :
    R.F r j r.dir (R.Ds r r.dir x) = R.D r.dir (R.F r j r.dir x) := by
  refine vec_ext (clean_extend _) (clean_extend _) ?_
  intro v s hs
  cases s with
  | root =>
    rw [D_root,F_pop_root]
    by_cases hit : ∃ p, R.assign r p = (j,v)
    · obtain ⟨p,e⟩ := hit
      rw [port_hit e,Ds,no_head (h _)]
    · exact port_miss hit _ _
  | tail b d =>
    by_cases eb : b = r.dir
    · subst b
      rw [D_at _ hs,F_pop_at _ _ hs,F_pop_tail _ _ hs]
      by_cases hit : ∃ p, R.assign r p = (j,v)
      · obtain ⟨p,e⟩ := hit
        rw [port_hit e,port_hit e,Ds,D_at _ (pop_valid e hs),atDepth]
      · rw [port_miss hit,port_miss hit]
    · rw [F_side _ _ _ eb,D_side _ _ eb]

theorem F_push_shift (j : Fin r.l) (hb : r.both = true)
    (h : ∀ u, R.Supported (R.side (!r.dir)) (x u)) :
    R.F r j (!r.dir) (R.Ds r (!r.dir) x) = R.D (!r.dir) (R.F r j (!r.dir) x) := by
  refine vec_ext (clean_extend _) (clean_extend _) ?_
  intro v s hs
  cases s with
  | root => rw [D_root,F_push_root]
  | tail b d =>
    by_cases eb : b = !r.dir
    · subst b
      rw [D_at _ hs]
      cases d with
      | zero => rw [F_push_one,atDepth,F_push_root]
      | succ d =>
        rw [F_push_tail _ _ hs,atDepth]
        cases d with
        | zero =>
          rw [F_push_one]
          by_cases hit : ∃ p, R.assign r p = (j,v)
          · obtain ⟨p,e⟩ := hit
            rw [port_hit e,Ds,no_head (h _)]
          · exact port_miss hit _ _
        | succ d =>
          rw [F_push_tail _ _ (prev_valid hs)]
          by_cases hit : ∃ p, R.assign r p = (j,v)
          · obtain ⟨p,e⟩ := hit
            rw [port_hit e,port_hit e,Ds,D_at _ (push_valid e hb hs),atDepth]
          · rw [port_miss hit,port_miss hit]
    · rw [F_side _ _ _ eb,D_side _ _ eb]

theorem F_shift (j : Fin r.l) (use : r.both = true ∨ i = r.dir)
    (h : ∀ u, R.Supported (R.side i) (x u)) :
    R.F r j i (R.Ds r i x) = R.D i (R.F r j i x) := by
  by_cases he : i = r.dir
  · subst i; exact F_pop_shift j h
  · have h' : i = !r.dir := by cases i <;> cases e : r.dir <;> simp_all
    subst i; exact F_push_shift j (use.resolve_right he) h

end Amplify.Fixed.Impl.Routes
