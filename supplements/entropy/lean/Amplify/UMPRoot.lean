import Amplify.UMPMaps

/-! Slot-labelled decoding and the first-edge identities for all three movements. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
variable {R : PartialRoutes τ} {r : I} {j : Fin (τ.rule r).l} {v : R.V} {p : R.Active r}
    {x y : R.Sources K r} {i b : Bool} {d : ℕ}

theorem T_inj (h : ∀ i, R.Supported (R.active r i) (x i))
    (miss : ∀ p : R.Missing r, R.get (x p.val.1) p.val.2 .root = 0)
    (hz : ∀ j, R.T r j x = 0) : x = 0 := by
  funext i
  refine vec_ext ?_
  intro v s _
  change R.get (x i) v s = R.get 0 v s
  rw [get_zero]
  cases s with
  | tail b d => exact active_tail (h i) v b d
  | root =>
    by_cases hm : (τ.rule r).meets i (R.loc v)
    · by_cases hkeep : R.keep r i v
      case neg => exact miss ⟨(i,v),hm,hkeep⟩
      let p : R.Active r := ⟨(i,v),hm,hkeep⟩
      obtain ⟨⟨j,w⟩,he⟩ : ∃ u, R.assign r p = u := ⟨_, rfl⟩
      change R.get (x p.val.1) p.val.2 .root = _
      rw [← port_hit he,← T_root,hz,get_zero]
    · exact outside (h i) _ _ (fun hh => hm hh.2)

theorem T_support (x : R.Sources K r) {P : R.V → Slot → Prop}
    (h : ∀ (p : R.Active r) v, R.assign r p = (j,v) → P v .root) :
    R.Supported P (R.T r j x) := by
  refine support_iff.mpr ?_
  intro v s hn
  cases s with
  | tail b d => exact T_tail _ _ _ _ _
  | root =>
    rw [T_root]
    exact port_miss (by rintro ⟨p,e⟩; exact hn (h p v e)) _ _

theorem T_state (x : R.Sources K r) (j : Fin (τ.rule r).l) :
    R.Supported (R.state ((τ.rule r).new j)) (R.T r j x) :=
  T_support x (fun _ _ e => ⟨rfl,(port_step e).1⟩)

theorem T_empty (hp : (τ.rule r).pop = true) (x : R.Sources K r) (j : Fin (τ.rule r).l) (he : (τ.rule r).popTop = none) :
    R.Supported (R.digit (τ.rule r).dir none) (R.T r j x) := by
  apply T_support
  intro p v e
  have h := (p.property.1.2 _ ((τ.rule r).active_pop hp)).trans he
  simp [digit,(port_step e).2.1 hp,List.head?_eq_none_iff.mp h]

theorem T_write (x : R.Sources K r) (j : Fin (τ.rule r).l) (hb : (τ.rule r).push = true) :
    R.Supported (R.digit (!(τ.rule r).dir) (some ((τ.rule r).write))) (R.T r j x) := by
  apply T_support
  intro p v e
  simp [digit,(port_step e).2.2.1 hb]

theorem DT_keep (x : R.Sources K r) (j : Fin (τ.rule r).l) (hb : (τ.rule r).push = true) :
    R.Supported (R.digit (!(τ.rule r).dir) (τ.rule r).keepTop) (R.D (!(τ.rule r).dir) (R.T r j x)) := by
  refine support_iff.mpr ?_
  intro v s hn
  cases s with
  | root => exact D_root _ _ _
  | tail b d =>
    by_cases e : b = !(τ.rule r).dir
    · subst b
      by_cases h : R.valid v (.tail (!(τ.rule r).dir) d)
      · rw [D_at _ h]
        cases d with
        | succ d => exact T_tail _ _ _ _ _
        | zero =>
          rw [atDepth,T_root]
          apply port_miss
          rintro ⟨p,e⟩
          apply hn
          simpa [digit,(port_step e).2.2.1 hb,Rule.keepTop,List.head?_eq_getElem?] using p.property.1.2 _ ((τ.rule r).active_push hb)
      · exact invalid _ h
    · exact D_side _ _ e _

theorem pop_valid (hp : (τ.rule r).pop = true) (e : R.assign r p = (j,v)) (h : R.valid v (.tail (τ.rule r).dir d)) :
    R.valid p.val.2 (.tail (τ.rule r).dir (d+1)) := by
  simp only [valid,(port_step e).2.1 hp,List.length_tail] at h ⊢
  omega

theorem push_valid (e : R.assign r p = (j,v)) (hb : (τ.rule r).push = true)
    (h : R.valid v (.tail (!(τ.rule r).dir) (d+1))) :
    R.valid p.val.2 (.tail (!(τ.rule r).dir) d) := by
  simpa only [valid,(port_step e).2.2.1 hb,List.length_cons,Nat.add_lt_add_iff_right] using h

theorem prev_valid (h : R.valid v (.tail i (d+1))) : R.valid v (.tail i d) :=
  Nat.lt_trans (Nat.lt_succ_self d) h

theorem F_pop_D (hp : (τ.rule r).pop = true) (h : ∀ i, R.Supported (R.active r i) (x i)) (j : Fin (τ.rule r).l)
    (hne : (τ.rule r).popTop ≠ none) : R.F r j (τ.rule r).dir (R.Ds r (τ.rule r).dir x) = R.T r j x := by
  refine vec_ext ?_
  intro v s hs
  cases s with
  | root =>
    rw [F_pop_root hp,T_root]
    by_cases hit : ∃ p, R.assign r p = (j,v)
    · obtain ⟨p,e⟩ := hit
      have h0 : R.valid p.val.2 (.tail (τ.rule r).dir 0) := by
        have htop := (p.property.1.2 _ ((τ.rule r).active_pop hp))
        apply List.length_pos_iff.mpr
        intro he
        exact hne (htop.symm.trans (by simp [he]))
      rw [port_hit e,port_hit e,Ds,D_at _ h0]
      rfl
    · rw [port_miss hit,port_miss hit]
  | tail b d =>
    rw [T_tail]
    by_cases eb : b = (τ.rule r).dir
    · subst b
      rw [F_pop_tail hp _ _ hs]
      by_cases hit : ∃ p, R.assign r p = (j,v)
      · obtain ⟨p,e⟩ := hit
        rw [port_hit e,Ds,D_at _ (pop_valid hp e hs),atDepth,active_tail (h _)]
      · exact port_miss hit _ _
    · exact F_side _ _ _ eb _

theorem F_push_D (h : ∀ i, R.Supported (R.active r i) (x i)) (j : Fin (τ.rule r).l)
    (hb : (τ.rule r).push = true) :
    R.F r j (!(τ.rule r).dir) (R.Ds r (!(τ.rule r).dir) x) = R.D (!(τ.rule r).dir) (R.D (!(τ.rule r).dir) (R.T r j x)) := by
  refine vec_ext ?_
  intro v s hs
  cases s with
  | root => rw [F_push_root hb,D_root]
  | tail b d =>
    by_cases eb : b = !(τ.rule r).dir
    · subst b
      rw [D_at _ hs]
      cases d with
      | zero => rw [F_push_one hb,atDepth,D_root]
      | succ d =>
        rw [F_push_tail hb _ _ hs,atDepth,D_at _ (prev_valid hs)]
        by_cases hit : ∃ p, R.assign r p = (j,v)
        · obtain ⟨p,e⟩ := hit
          rw [port_hit e,Ds,D_at _ (push_valid e hb hs)]
          cases d with
          | zero => rw [atDepth,T_root,port_hit e]
          | succ d => rw [atDepth,active_tail (h _),T_tail]
        · rw [port_miss hit]
          cases d with
          | zero => rw [atDepth,T_root,port_miss hit]
          | succ d => rw [atDepth,T_tail]
    · rw [F_side _ _ _ eb,D_side _ _ eb]

theorem T_stay (x : R.Sources K r) (j : Fin (τ.rule r).l) (hs : (τ.rule r).moving = false) :
    R.Supported (R.digit true ((τ.rule r).top true)) (R.T r j x) := by
  apply T_support
  intro p v e
  simpa [digit,(port_step e).2.2.2 hs] using p.property.1.2 true (.inr rfl)

theorem stay_valid (e : R.assign r p = (j,v)) (hs : (τ.rule r).moving = false)
    (h : R.valid v (.tail true d)) : R.valid p.val.2 (.tail true d) := by
  simpa only [valid,(port_step e).2.2.2 hs] using h

theorem F_stay_D (h : ∀ i, R.Supported (R.active r i) (x i)) (j : Fin (τ.rule r).l)
    (hm : (τ.rule r).moving = false) :
    R.F r j true (R.Ds r true x) = R.D true (R.T r j x) := by
  refine vec_ext ?_
  intro v s hs
  cases s with
  | root => rw [F_stay_root hm,D_root]
  | tail b d =>
    by_cases eb : b = true
    · subst b
      rw [D_at _ hs,F_stay_tail hm _ _ hs]
      by_cases hit : ∃ p, R.assign r p = (j,v)
      · obtain ⟨p,e⟩ := hit
        rw [port_hit e,Ds,D_at _ (stay_valid e hm hs)]
        cases d with
        | zero => rw [atDepth,T_root,port_hit e]
        | succ d => rw [atDepth,active_tail (h _),T_tail]
      · rw [port_miss hit]
        cases d with
        | zero => rw [atDepth,T_root,port_miss hit]
        | succ d => rw [atDepth,T_tail]
    · rw [F_side _ _ _ eb,D_side _ _ eb]

end Amplify.U.PartialRoutes

