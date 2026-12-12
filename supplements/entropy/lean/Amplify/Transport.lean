import Amplify.Budget

/-! Evidence transport for one machine instruction. At the previously occupied
head the transport uses the root gadget. At positive depth the incoming two
readings pay for the two auxiliary variables. Only the popping side may need
a mask at the *new* head, and we pay for this separately. -/
noncomputable section
namespace Amplify
variable {Q A L : Type} [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {ε : ℝ} {t : ℕ} {z b : ℤ} {x : Config Q A}
  {i : Bool} {c : Col} {l : List A} {T : Tape Q A L} {M : Machine Q A}
  {a : Act Q A} {r : Guard Q A} {K : L}

omit [OrderBot L] in
theorem Tape.split_pair {d : A} (e : T.stackPair c i b (d::l) ≤ K) :
    pairR (T.u b) c i (some d) ≤ K ∧ pairD (T.e b i) c i ≤ K ∧
      T.stackPair c i (b+offset i) l ≤ K := by
  simp only [stackPair, pairR, pairD, pairAt, stack, sup_le_iff] at e ⊢
  tauto

theorem Tape.other_mem {w : ℤ} (hw : w ∈ window t) (ne : w ≠ z)
    (dir : side z w = !a.s) (r : Guard Q A) (c : Col) :
    T.u w (.p r c (!a.s)) ≤ T.allMasks t z r a c := by
  apply T.mask_mem hw ne _ dir
  intro eq
  simp [eq] at dir

namespace Local
variable [Fintype Q] [Fintype A]
variable (ok : Local M T H ε t) (sh : Shannon H)
include ok sh

theorem pay_aux (hb : b ∈ window t) (din : pairD (T.e b i) c i ≤ K) :
    condH H (pairL (T.u (b+offset i)) c i) K ≤ ε + ε := by
  have w := ok.bridge b hb i
  exact sh.combine (sh.charge (w.l (first c)) (le_sup_left.trans din))
    (sh.charge (w.l (second c)) (le_sup_right.trans din))

theorem transport_tail (act : M.action r = some a)
    (hp : ∀ w ∈ window t, w ≠ z → side z w = i → T.u w (.p r c i) ≤ K)
    (hb : b ∈ window t) (f : Within t (b+offset i) i l)
    (ne : b+offset i ≠ z) (dir : side z (b+offset i) = i)
    (din : pairD (T.e b i) c i ≤ K) (e : T.stackPair c i (b+offset i) l ≤ K) :
    condH H (T.stack c i (b+offset i) l) K ≤ (6*(l.length:ℝ)+3)*ε := by
  induction l generalizing b with
  | nil =>
    have u := ok.tail _ f.here r a c i act
    have mask := hp _ f.here ne dir
    have aux := ok.pay_aux sh hb din
    have old : pairR (T.u (b+offset i)) c i none ≤ K := e
    have d := sh.charge (u.digit none)
      (sup_le (sup_le (mask.trans le_sup_right) le_sup_left) (old.trans le_sup_right) :
        _ ≤ pairL (T.u (b+offset i)) c i ⊔ K)
    have h := (sh.via _ _ _).trans (add_le_add aux d)
    rw [Tape.stack, List.length_nil]
    push_cast
    linarith only [h]
  | cons d l ih =>
    have u := ok.tail _ f.here r a c i act
    have mask := hp _ f.here ne dir
    have aux := ok.pay_aux sh hb din
    obtain ⟨old, dout, es⟩ := Tape.split_pair e
    obtain ⟨ne', dir'⟩ := side_next dir
    have mask' := hp _ f.next.here ne' dir'
    have dig := sh.charge (u.digit (some d))
      (sup_le (sup_le (mask.trans le_sup_right) le_sup_left) (old.trans le_sup_right) :
        _ ≤ pairL (T.u (b+offset i)) c i ⊔ K)
    have edge := sh.charge u.d
      (sup_le (sup_le (sup_le mask mask' |>.trans le_sup_right) le_sup_left)
        (dout.trans le_sup_right) : _ ≤ pairL (T.u (b+offset i)) c i ⊔ K)
    have hd := (sh.via _ _ _).trans (add_le_add aux dig)
    have he := (sh.via _ _ _).trans (add_le_add aux edge)
    have h := sh.combine (sh.combine hd he) (ih f.here f.next ne' dir' dout es)
    rw [Tape.stack, List.length_cons]
    push_cast
    linarith only [h]

variable (nn : 0 ≤ ε)
include nn

theorem transport_pop (p : Located t z x) (act : M.action x.guard = some a)
    (e : T.evPair z x c ≤ K) (g : T.allMasks t z x.guard a c ≤ K) :
    condH H (T.stack c a.s (z+offset a.s) (x.stack a.s).tail) K ≤
      (6*((x.stack a.s).length:ℝ)+1)*ε := by
  have root := ok.root _ p.head _ _ c act
  have guard := (T.pair_guard _ _ _).trans e
  have ctr := (T.center_mem p a c).trans g
  have gt := sup_le guard (le_sup_left.trans ctr)
  have st := (T.pair_stack _ _ _ a.s).trans e
  have fit := p.fits a.s
  cases eq : x.stack a.s with
  | nil =>
    have t₀ : x.guard.2 a.s = none := by simp [Config.guard, Config.top, eq]
    have w := sh.charge (root.emptyPop t₀) gt
    simpa [Tape.stack] using w
  | cons d l =>
    rw [eq] at st fit
    obtain ⟨_, din, es⟩ := Tape.split_pair st
    have t₁ : x.guard.2 a.s ≠ none := by simp [Config.guard, Config.top, eq]
    have pop := sh.charge (root.nonemptyPop t₁) (sup_le gt din)
    let P := T.u (z+offset a.s) (.p x.guard c a.s)
    have hp : ∀ w ∈ window t, w ≠ z → side z w = a.s →
        T.u w (.p x.guard c a.s) ≤ P ⊔ K := by
      intro w hw ne dir
      by_cases eq' : w = z + offset a.s
      · subst w; exact le_sup_left
      exact ((T.mask_mem hw ne eq' dir x.guard c).trans g).trans le_sup_right
    have h := ok.transport_tail sh act hp p.head fit.next (offset_ne _ _).symm
      (side_adj _ _) (din.trans le_sup_right) (es.trans le_sup_right)
    have w := (sh.via _ _ _).trans (add_le_add pop h)
    rw [List.tail_cons, List.length_cons]
    push_cast
    linarith only [w, nn]

theorem transport_retained (p : Located t z x) (act : M.action x.guard = some a)
    (e : T.evPair z x c ≤ K) (g : T.allMasks t z x.guard a c ≤ K) :
    condH H (T.stack c (!a.s) z (x.stack (!a.s))) K ≤
      (6*((x.stack (!a.s)).length:ℝ)+1)*ε := by
  have root := ok.root _ p.head _ _ c act
  have guard := (T.pair_guard _ _ _).trans e
  have ctr := (T.center_mem p a c).trans g
  have gw := sup_le guard (le_sup_right.trans ctr)
  have top := sh.charge root.oldTop gw
  have st := (T.pair_stack _ _ _ (!a.s)).trans e
  have fit := p.fits (!a.s)
  change condH H (T.u z (.digit c (!a.s) (x.stack (!a.s)).head?)) K ≤ ε at top
  cases eq : x.stack (!a.s) with
  | nil =>
    simpa [Tape.stack, eq] using top
  | cons d l =>
    rw [eq] at st fit top
    obtain ⟨_, din, es⟩ := Tape.split_pair st
    have hp : ∀ w ∈ window t, w ≠ z → side z w = !a.s →
        T.u w (.p x.guard c (!a.s)) ≤ K := by
      intro w hw ne dir
      exact (T.other_mem hw ne dir x.guard c).trans g
    have m := hp _ fit.next.here (offset_ne _ _).symm (side_adj _ _)
    have edge := sh.charge (ok.push z p.head _ _ c act) (sup_le (sup_le gw m) din)
    have h := ok.transport_tail sh act hp p.head fit.next (offset_ne _ _).symm
      (side_adj _ _) din es
    have w := sh.combine (sh.combine top edge) h
    rw [Tape.stack, List.length_cons]
    push_cast
    simp only [List.head?_cons] at w
    linarith only [w, nn]

theorem transport_push (p : Located t z x) (act : M.action x.guard = some a)
    (e : T.evPair z x c ≤ K) (g : T.allMasks t z x.guard a c ≤ K) :
    condH H (T.stack c (!a.s) (z+offset a.s) (a.b :: x.stack (!a.s))) K ≤
      (6*((x.stack (!a.s)).length:ℝ)+3)*ε := by
  have root := ok.root _ p.head _ _ c act
  have guard := (T.pair_guard _ _ _).trans e
  have ctr := (T.center_mem p a c).trans g
  have gt := sup_le guard (le_sup_left.trans ctr)
  have w := sh.combine (sh.combine (sh.charge root.newTop gt) (sh.charge root.firstD ctr))
    (ok.transport_retained sh nn p act e g)
  rw [Tape.stack, return_step]
  linarith only [w]

omit ok sh nn [OrderBot L] [Fintype Q] [Fintype A] in
theorem split_ev (T : Tape Q A L) (a : Act Q A) (c : Col) (w : ℤ) (x : Config Q A) :
    T.ev w (x.move a) c =
      T.u w (.state c a.q) ⊔ T.stack c a.s w (x.stack a.s).tail ⊔
        T.stack c (!a.s) w (a.b :: x.stack (!a.s)) := by
  cases a with
  | mk q s b =>
    cases s <;> simp [Config.move, Tape.ev]
    rw [sup_assoc, sup_assoc, sup_comm (T.stack c false _ _)]

theorem ev_transport (p : Located t z x) (act : M.action x.guard = some a)
    (c : Col) : condH H (T.ev (z+offset a.s) (x.move a) c)
      (T.evPair z x c ⊔ T.allMasks t z x.guard a c) ≤ 6*((t:ℝ)+2)*ε := by
  let K := T.evPair z x c ⊔ T.allMasks t z x.guard a c
  have e : T.evPair z x c ≤ K := le_sup_left
  have g : T.allMasks t z x.guard a c ≤ K := le_sup_right
  have root := ok.root _ p.head _ _ c act
  have gt := sup_le ((T.pair_guard _ _ _).trans e)
    (le_sup_left.trans ((T.center_mem p a c).trans g))
  have pop := ok.transport_pop sh nn p act e g
  have push := ok.transport_push sh nn p act e g
  have w := sh.combine (sh.combine (sh.charge root.state gt) pop) push
  have len : ((x.stack a.s).length:ℝ) + (x.stack (!a.s)).length ≤ (t:ℝ) := by
    cases h : a.s
    · exact_mod_cast p.2.2
    · rw [add_comm]; exact_mod_cast p.2.2
  rw [split_ev]
  linarith only [w, nn, mul_le_mul_of_nonneg_right len nn]

end Local
end Amplify
