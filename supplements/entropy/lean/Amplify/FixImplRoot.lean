import Amplify.FixImplMaps

/-! The port map decodes all k active sources together. Its root, first
digit and second digit obey the pop and push square identities. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

variable {R : Routes M a n} {r : Tag M} {j : Fin r.l} {v : R.V} {p : R.Active r}
    {x y : R.Sources r} {i b : Bool} {d : ℕ}

theorem T_inj (h : ∀ i, R.Supported (R.active r) (x i))
    (hz : ∀ j, R.T r j x = 0) : x = 0 := by
  funext i
  refine vec_ext (supported_clean (h i)) clean_zero ?_
  intro v s _
  change R.get (x i) v s = R.get 0 v s
  rw [get_zero]
  cases s with
  | tail b d => exact active_tail (h i) v b d
  | root =>
    by_cases hm : (R.loc v).meets a r
    · let p : R.Active r := ⟨i,⟨v,hm⟩⟩
      obtain ⟨⟨j,w⟩,he⟩ : ∃ u, R.assign r p = u := ⟨_, rfl⟩
      change R.get (x p.1) p.2.val .root = _
      rw [← port_hit he,← T_root,hz,get_zero]
    · exact outside (h i) _ _ (fun hh => hm hh.2)

theorem T_support (x : R.Sources r) {P : R.V → Slot → Prop}
    (h : ∀ (p : R.Active r) v, R.assign r p = (j,v) → P v .root) :
    R.Supported P (R.T r j x) := by
  refine support_iff.mpr ⟨clean_extend _,?_⟩
  intro v s hn
  cases s with
  | tail b d => exact T_tail _ _ _ _ _
  | root =>
    rw [T_root]
    exact port_miss (by rintro ⟨p,e⟩; exact hn (h p v e)) _ _

theorem T_state (x : R.Sources r) (j : Fin r.l) :
    R.Supported (R.state (r.new j)) (R.T r j x) :=
  T_support x (fun _ _ e => ⟨rfl,(port_step e).1⟩)

theorem T_empty (x : R.Sources r) (j : Fin r.l) (he : r.popTop a = none) :
    R.Supported (R.digit r.dir none) (R.T r j x) := by
  apply T_support
  intro p v e
  have h := p.2.property.2.1.trans he
  simp [digit,(port_step e).2.1,List.head?_eq_none_iff.mp h]

theorem T_write (x : R.Sources r) (j : Fin r.l) (hb : r.both = true) :
    R.Supported (R.digit (!r.dir) (some (r.write a))) (R.T r j x) := by
  apply T_support
  intro p v e
  simp [digit,(port_step e).2.2 hb]

theorem DT_keep (x : R.Sources r) (j : Fin r.l) (hb : r.both = true) :
    R.Supported (R.digit (!r.dir) r.keepTop) (R.D (!r.dir) (R.T r j x)) := by
  refine support_iff.mpr ⟨clean_extend _,?_⟩
  intro v s hn
  cases s with
  | root => exact D_root _ _ _
  | tail b d =>
    by_cases e : b = !r.dir
    · subst b
      by_cases h : R.valid v (.tail (!r.dir) d)
      · rw [D_at _ h]
        cases d with
        | succ d => exact T_tail _ _ _ _ _
        | zero =>
          rw [atDepth,T_root]
          apply port_miss
          rintro ⟨p,e⟩
          apply hn
          simpa [digit,(port_step e).2.2 hb,List.head?_eq_getElem?] using p.2.property.2.2 hb
      · exact invalid _ h
    · exact D_side _ _ e _

theorem pop_valid (e : R.assign r p = (j,v)) (h : R.valid v (.tail r.dir d)) :
    R.valid p.2.val (.tail r.dir (d+1)) := by
  simp only [valid,(port_step e).2.1,List.length_tail] at h ⊢
  omega

theorem push_valid (e : R.assign r p = (j,v)) (hb : r.both = true)
    (h : R.valid v (.tail (!r.dir) (d+1))) :
    R.valid p.2.val (.tail (!r.dir) d) := by
  simpa only [valid,(port_step e).2.2 hb,List.length_cons,Nat.add_lt_add_iff_right] using h

theorem prev_valid (h : R.valid v (.tail i (d+1))) : R.valid v (.tail i d) :=
  Nat.lt_trans (Nat.lt_succ_self d) h

theorem F_pop_D (h : ∀ i, R.Supported (R.active r) (x i)) (j : Fin r.l)
    (hne : r.popTop a ≠ none) : R.F r j r.dir (R.Ds r r.dir x) = R.T r j x := by
  refine vec_ext (clean_extend _) (clean_extend _) ?_
  intro v s hs
  cases s with
  | root =>
    rw [F_pop_root,T_root]
    by_cases hit : ∃ p, R.assign r p = (j,v)
    · obtain ⟨p,e⟩ := hit
      have h0 : R.valid p.2.val (.tail r.dir 0) := by
        have htop := p.2.property.2.1
        apply List.length_pos_iff.mpr
        intro he
        exact hne (htop.symm.trans (by simp [he]))
      rw [port_hit e,port_hit e,Ds,D_at _ h0]
      rfl
    · rw [port_miss hit,port_miss hit]
  | tail b d =>
    rw [T_tail]
    by_cases eb : b = r.dir
    · subst b
      rw [F_pop_tail _ _ hs]
      by_cases hit : ∃ p, R.assign r p = (j,v)
      · obtain ⟨p,e⟩ := hit
        rw [port_hit e,Ds,D_at _ (pop_valid e hs),atDepth,active_tail (h _)]
      · exact port_miss hit _ _
    · exact F_side _ _ _ eb _

theorem F_push_D (h : ∀ i, R.Supported (R.active r) (x i)) (j : Fin r.l)
    (hb : r.both = true) :
    R.F r j (!r.dir) (R.Ds r (!r.dir) x) = R.D (!r.dir) (R.D (!r.dir) (R.T r j x)) := by
  refine vec_ext (clean_extend _) (clean_extend _) ?_
  intro v s hs
  cases s with
  | root => rw [F_push_root,D_root]
  | tail b d =>
    by_cases eb : b = !r.dir
    · subst b
      rw [D_at _ hs]
      cases d with
      | zero => rw [F_push_one,atDepth,D_root]
      | succ d =>
        rw [F_push_tail _ _ hs,atDepth,D_at _ (prev_valid hs)]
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

end Amplify.Fixed.Impl.Routes
