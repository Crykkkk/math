import Amplify.UMPRoot

/-! The tail shift commutes with depth on positive-depth strings, including a stationary update. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
variable {R : PartialRoutes τ} {r : I} {j : Fin (τ.rule r).l} {v : R.V} {p : R.Active r}
    {x y : R.Sources K r} {i b : Bool} {d : ℕ}

theorem F_pop_digit (hp : (τ.rule r).pop = true) {b : Option A} (j : Fin (τ.rule r).l)
    (h : ∀ i, R.Supported (R.digit (τ.rule r).dir b) (x i)) :
    R.Supported (R.digit (τ.rule r).dir b) (R.F r j (τ.rule r).dir x) := by
  refine support_iff.mpr ?_
  intro v s hn
  by_cases hs : R.valid v s
  · cases s with
    | root =>
      rw [F_pop_root hp]
      by_cases hit : ∃ p, R.assign r p = (j,v)
      · obtain ⟨p,e⟩ := hit
        rw [port_hit e]
        apply outside (h _)
        simpa [digit,(port_step e).2.1 hp,List.head?_eq_getElem?] using hn
      · exact port_miss hit _ _
    | tail t d =>
      by_cases ht : t = (τ.rule r).dir
      · subst t
        rw [F_pop_tail hp _ _ hs]
        by_cases hit : ∃ p, R.assign r p = (j,v)
        · obtain ⟨p,e⟩ := hit
          rw [port_hit e]
          apply outside (h _)
          simpa [digit,(port_step e).2.1 hp] using hn
        · exact port_miss hit _ _
      · exact F_side _ _ _ ht _
  · exact invalid _ hs

theorem F_push_digit {b : Option A} (j : Fin (τ.rule r).l) (hb : (τ.rule r).push = true)
    (h : ∀ i, R.Supported (R.digit (!(τ.rule r).dir) b) (x i)) :
    R.Supported (R.digit (!(τ.rule r).dir) b) (R.F r j (!(τ.rule r).dir) x) := by
  refine support_iff.mpr ?_
  intro v s hn
  by_cases hs : R.valid v s
  · cases s with
    | root => exact F_push_root hb _ _ _
    | tail t d =>
      by_cases ht : t = !(τ.rule r).dir
      · subst t
        cases d with
        | zero => exact F_push_one hb _ _ _
        | succ d =>
          rw [F_push_tail hb _ _ hs]
          by_cases hit : ∃ p, R.assign r p = (j,v)
          · obtain ⟨p,e⟩ := hit
            rw [port_hit e]
            apply outside (h _)
            simpa [digit,(port_step e).2.2.1 hb] using hn
          · exact port_miss hit _ _
      · exact F_side _ _ _ ht _
  · exact invalid _ hs

theorem no_head {y : R.Vec K} (h : R.Supported (R.side i) y) (v : R.V) :
    R.get (R.D i y) v (.tail i 0) = 0 := by
  by_cases hs : R.valid v (.tail i 0)
  · rw [D_at _ hs,atDepth,side_root h]
  · exact invalid _ hs

theorem F_pop_at (hp : (τ.rule r).pop = true) (j : Fin (τ.rule r).l) (x : R.Sources K r) (hs : R.valid v (.tail (τ.rule r).dir d)) :
    R.get (R.F r j (τ.rule r).dir x) v (atDepth (τ.rule r).dir d) = R.portBit r j x v (.tail (τ.rule r).dir d) := by
  cases d with
  | zero => exact F_pop_root hp _ _ _
  | succ d => exact F_pop_tail hp _ _ (prev_valid hs)

theorem F_pop_shift (hp : (τ.rule r).pop = true) (j : Fin (τ.rule r).l) (h : ∀ u, R.Supported (R.side (τ.rule r).dir) (x u)) :
    R.F r j (τ.rule r).dir (R.Ds r (τ.rule r).dir x) = R.D (τ.rule r).dir (R.F r j (τ.rule r).dir x) := by
  refine vec_ext ?_
  intro v s hs
  cases s with
  | root =>
    rw [D_root,F_pop_root hp]
    by_cases hit : ∃ p, R.assign r p = (j,v)
    · obtain ⟨p,e⟩ := hit
      rw [port_hit e,Ds,no_head (h _)]
    · exact port_miss hit _ _
  | tail b d =>
    by_cases eb : b = (τ.rule r).dir
    · subst b
      rw [D_at _ hs,F_pop_at hp _ _ hs,F_pop_tail hp _ _ hs]
      by_cases hit : ∃ p, R.assign r p = (j,v)
      · obtain ⟨p,e⟩ := hit
        rw [port_hit e,port_hit e,Ds,D_at _ (pop_valid hp e hs),atDepth]
      · rw [port_miss hit,port_miss hit]
    · rw [F_side _ _ _ eb,D_side _ _ eb]

theorem F_push_shift (j : Fin (τ.rule r).l) (hb : (τ.rule r).push = true)
    (h : ∀ u, R.Supported (R.side (!(τ.rule r).dir)) (x u)) :
    R.F r j (!(τ.rule r).dir) (R.Ds r (!(τ.rule r).dir) x) = R.D (!(τ.rule r).dir) (R.F r j (!(τ.rule r).dir) x) := by
  refine vec_ext ?_
  intro v s hs
  cases s with
  | root => rw [D_root,F_push_root hb]
  | tail b d =>
    by_cases eb : b = !(τ.rule r).dir
    · subst b
      rw [D_at _ hs]
      cases d with
      | zero => rw [F_push_one hb,atDepth,F_push_root hb]
      | succ d =>
        rw [F_push_tail hb _ _ hs,atDepth]
        cases d with
        | zero =>
          rw [F_push_one hb]
          by_cases hit : ∃ p, R.assign r p = (j,v)
          · obtain ⟨p,e⟩ := hit
            rw [port_hit e,Ds,no_head (h _)]
          · exact port_miss hit _ _
        | succ d =>
          rw [F_push_tail hb _ _ (prev_valid hs)]
          by_cases hit : ∃ p, R.assign r p = (j,v)
          · obtain ⟨p,e⟩ := hit
            rw [port_hit e,port_hit e,Ds,D_at _ (push_valid e hb hs),atDepth]
          · rw [port_miss hit,port_miss hit]
    · rw [F_side _ _ _ eb,D_side _ _ eb]

theorem F_stay_digit {b : Option A} (j : Fin (τ.rule r).l) (hm : (τ.rule r).moving = false)
    (h : ∀ i, R.Supported (R.digit true b) (x i)) :
    R.Supported (R.digit true b) (R.F r j true x) := by
  refine support_iff.mpr ?_
  intro v s hn
  by_cases hs : R.valid v s
  · cases s with
    | root => exact F_stay_root hm _ _ _
    | tail t d =>
      by_cases ht : t = true
      · subst t
        rw [F_stay_tail hm _ _ hs]
        by_cases hit : ∃ p, R.assign r p = (j,v)
        · obtain ⟨p,e⟩ := hit
          rw [port_hit e]
          apply outside (h _)
          simpa [digit,(port_step e).2.2.2 hm] using hn
        · exact port_miss hit _ _
      · exact F_side _ _ _ ht _
  · exact invalid _ hs

theorem F_stay_shift (j : Fin (τ.rule r).l) (hm : (τ.rule r).moving = false)
    (h : ∀ u, R.Supported (R.side true) (x u)) :
    R.F r j true (R.Ds r true x) = R.D true (R.F r j true x) := by
  refine vec_ext ?_
  intro v s hs
  cases s with
  | root => rw [D_root,F_stay_root hm]
  | tail b d =>
    by_cases eb : b = true
    · subst b
      rw [D_at _ hs,F_stay_tail hm _ _ hs]
      cases d with
      | zero =>
        rw [atDepth,F_stay_root hm]
        by_cases hit : ∃ p, R.assign r p = (j,v)
        · obtain ⟨p,e⟩ := hit
          rw [port_hit e,Ds,no_head (h _)]
        · exact port_miss hit _ _
      | succ d =>
        rw [atDepth,F_stay_tail hm _ _ (prev_valid hs)]
        by_cases hit : ∃ p, R.assign r p = (j,v)
        · obtain ⟨p,e⟩ := hit
          rw [port_hit e,port_hit e,Ds,D_at _ (stay_valid e hm hs),atDepth]
        · rw [port_miss hit,port_miss hit]
    · rw [F_side _ _ _ eb,D_side _ _ eb]

theorem active_cases (use : (τ.rule r).active i) :
    (i = (τ.rule r).dir ∧ (τ.rule r).pop = true) ∨
    (i = (!(τ.rule r).dir) ∧ (τ.rule r).push = true) ∨
    (i = true ∧ (τ.rule r).moving = false) := by
  have d := (τ.rule r).orientPop
  have e := (τ.rule r).orientPush
  simp only [Rule.active, Rule.both] at use
  cases i <;> cases hp : (τ.rule r).pop <;> cases hv : (τ.rule r).push <;>
    cases hd : (τ.rule r).dir <;> simp_all [Rule.moving]

theorem F_digit {b : Option A} (j : Fin (τ.rule r).l) (use : (τ.rule r).active i)
    (h : ∀ u, R.Supported (R.digit i b) (x u)) :
    R.Supported (R.digit i b) (R.F r j i x) := by
  rcases active_cases use with ⟨rfl,hp⟩|⟨rfl,hp⟩|⟨rfl,hm⟩
  · exact F_pop_digit hp j h
  · exact F_push_digit j hp h
  · exact F_stay_digit j hm h

theorem F_shift (j : Fin (τ.rule r).l) (use : (τ.rule r).active i)
    (h : ∀ u, R.Supported (R.side i) (x u)) :
    R.F r j i (R.Ds r i x) = R.D i (R.F r j i x) := by
  rcases active_cases use with ⟨rfl,hp⟩|⟨rfl,hp⟩|⟨rfl,hm⟩
  · exact F_pop_shift hp j h
  · exact F_push_shift j hp h
  · exact F_stay_shift j hm h

end Amplify.U.PartialRoutes

