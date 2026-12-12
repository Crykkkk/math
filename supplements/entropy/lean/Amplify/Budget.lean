import Amplify.Tape
/-! Correlation and mask budgets for a single step of the unfolded tape. -/
noncomputable section
namespace Amplify
open Finset
variable {Q A L : Type} [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {ε : ℝ} {t : ℕ} {z : ℤ} {x : Config Q A}
  {i : Bool} {l : List A} {T : Tape Q A L} {M : Machine Q A}

omit [OrderBot L] in
theorem src_eq (u : Site Q A L) (c : Col) :
    src u c ⊔ u (.frame c) = frames u := by
  fin_cases c <;> simp [src, pairAt, first, second, frames, sup_comm, sup_assoc]
  exact sup_left_comm ..

theorem Shannon.pair_le_tc (sh : Shannon H) (u : Site Q A L) (c : Col) :
    mi H (u (.frame (first c))) (u (.frame (second c))) ≤ frameTC H u := by
  have t := sh.subadd (src u c) (u (.frame c))
  rw [src_eq] at t
  unfold frameTC mi
  unfold src pairAt at t
  fin_cases c <;> simp [first, second] at * <;> linarith

theorem Shannon.frameTC_nonneg (sh : Shannon H) (u : Site Q A L) :
    0 ≤ frameTC H u := (sh.mi_nonneg _ _).trans (sh.pair_le_tc u 0)

variable [Fintype Q] [Fintype A]

theorem frames_packet (u : Site Q A L) : frames u ≤ packet u :=
  sup_le (sup_le (le_sup (f:=u) (mem_univ _)) (le_sup (f:=u) (mem_univ _)))
    (le_sup (f:=u) (mem_univ _))

theorem src_packet (u : Site Q A L) (c : Col) : src u c ≤ packet u :=
  sup_le (le_sup (f:=u) (mem_univ _)) (le_sup (f:=u) (mem_univ _))

namespace Local
variable (ok : Local M T H ε t) (sh : Shannon H) (nn : 0 ≤ ε)
include ok sh

theorem stack_cost (f : Within t z i l) (j : Col) :
    condH H (T.stack j i z l) (T.cells j (window t)) ≤ (2*(l.length:ℝ)+1)*ε := by
  induction l generalizing z with
  | nil =>
    have d := (ok.one z f.here).digit j i none
    have r := sh.charge d (Finset.le_sup (f:=fun b => T.u b (.frame j)) f.here)
    simpa [Tape.stack, Tape.cells] using r
  | cons a l ih =>
    have c := (ok.one z f.here).digit j i (some a)
    have d := (ok.bridge z f.here i).d j
    have z₁ : T.u z (.frame j) ≤ T.cells j (window t) :=
      Finset.le_sup (f:=fun b => T.u b (.frame j)) f.here
    have z₂ : T.u (z+offset i) (.frame j) ≤ T.cells j (window t) :=
      Finset.le_sup (f:=fun b => T.u b (.frame j)) f.next.here
    have b := sh.combine (sh.charge c z₁) (sh.charge d (sup_le z₁ z₂))
    have w := sh.combine b (ih f.next)
    rw [Tape.stack, List.length_cons]
    push_cast
    linarith only [w]

include nn

theorem ev_cost (p : Located t z x) (j : Col) :
    condH H (T.ev z x j) (T.cells j (window t)) ≤ 3*((t:ℝ)+2)*ε := by
  have z₁ : T.u z (.frame j) ≤ T.cells j (window t) :=
    Finset.le_sup (f:=fun b => T.u b (.frame j)) p.head
  have w := sh.combine (sh.combine (sh.charge ((ok.one z p.head).state j x.q) z₁)
    (ok.stack_cost sh (p.fits false) j)) (ok.stack_cost sh (p.fits true) j)
  have len : ((x.stack false).length:ℝ) + (x.stack true).length ≤ (t:ℝ) := by
    exact_mod_cast p.2.2
  unfold Tape.ev
  linarith only [w, mul_le_mul_of_nonneg_right len nn, nn, mul_nonneg (Nat.cast_nonneg t) nn]

theorem evPair_cost (p : Located t z x) (c : Col) :
    condH H (T.evPair z x c) (T.sources c (window t)) ≤ 6*((t:ℝ)+2)*ε := by
  rw [Tape.sources_eq]
  have w := sh.combine (sh.charge (ok.ev_cost sh nn p (first c))
    (le_sup_left (b:=T.cells (second c) (window t))))
    (sh.charge (ok.ev_cost sh nn p (second c)) le_sup_right)
  unfold Tape.evPair pairAt
  linarith only [w]

theorem columns_mi (c : Col) :
    mi H (T.cells (first c) (window t)) (T.cells (second c) (window t)) ≤
      4*((t:ℝ)+2)*ε := by
  let f b := T.u b (.frame (first c))
  let g b := T.u b (.frame (second c))
  have w := sh.mi_sum (window t) f g
  have r : tc H (window t) (fun b => f b ⊔ g b) ≤ 2*((t:ℝ)+2)*ε :=
    (sh.tc_mono (g:=fun b => packet (T.u b))
      (fun i _ => src_packet (T.u i) c)).trans ok.corr
  have d : ∑ b ∈ window t, mi H (f b) (g b) ≤ ((window t).card : ℝ)*ε :=
    sum_bound fun b hb => (sh.pair_le_tc (T.u b) c).trans (ok.one b hb).tc
  change mi H ((window t).sup f) ((window t).sup g) ≤ _
  linarith only [w, r, d, mul_le_mul_of_nonneg_right (window_size t) nn]

theorem sources_lb (p : Located t z x) (c : Col) :
    T.bits H z x (first c) + T.bits H z x (second c) ≤
    condH H (src (T.u z) c) (T.evPair z x c) + 10*((t:ℝ)+2)*ε := by
  have w := sh.two_sources (T.u z (.frame (first c))) (T.u z (.frame (second c)))
    (T.ev z x (first c)) (T.ev z x (second c))
  have mem (j : Col) : T.u z (.frame j) ≤ T.cells j (window t) :=
    Finset.le_sup (f:=fun b => T.u b (.frame j)) p.head
  have h := sh.mi_mono (sup_le_sup (mem (first c)) (le_refl (T.ev z x (first c))))
    (sup_le_sup (mem (second c)) (le_refl (T.ev z x (second c))))
  have l := sh.mi_grow (T.cells (first c) (window t)) (T.cells (second c) (window t))
    (T.ev z x (first c)) (T.ev z x (second c))
  unfold Tape.bits Tape.evPair src pairAt
  linarith only [w,h,l,ok.columns_mi sh nn c,ok.ev_cost sh nn p (first c),ok.ev_cost sh nn p (second c)]

theorem masks_mi (p : Located t z x) (a : Act Q A)
    (act : M.action x.guard = some a) (c : Col) :
    mi H (T.allMasks t z x.guard a c) (T.sources c (window t)) ≤ 8*((t:ℝ)+2)*ε := by
  let y := z + offset a.s
  let k := mergeAt z y (fun b => frames (T.u b))
  let f := mergeAt z y (fun b => src (T.u b) c)
  let g := T.masks z x.guard a c
  have hy : y ∈ window t := p.adj a.s
  have hz := p.head
  have tcF := sh.tc_mono (s:=window t) (f:=fun b => frames (T.u b))
    (g:=fun b => packet (T.u b)) (fun b _ => frames_packet (T.u b))
  have kt : tc H (window t) k ≤ 2*((t:ℝ)+2)*ε :=
    (sh.merge_tc hz hy (offset_ne z a.s) _).trans (tcF.trans ok.corr)
  have facts : ∀ b ∈ window t, f b ≤ k b ∧ mi H (g b) (f b) ≤ ε ∧
      condH H (g b) (k b) ≤ ε := by
    intro b hb
    have le (w : ℤ) : src (T.u w) c ≤ frames (T.u w) := by
      rw [← src_eq _ c]; exact le_sup_left
    by_cases bz : b = z
    · subst b
      have r := ok.root z hz x.guard a c act
      simp only [g, f, k, Tape.masks, Tape.center, mergeAt, if_pos]
      exact ⟨sup_le_sup (le z) (le y), r.jointMI, r.jointFD⟩
    by_cases by' : b = y
    · change b = z + offset a.s at by'
      simp [g, f, k, Tape.masks, mergeAt, y, by', (offset_ne z a.s).symm,
        mi, condH, sh.empty, nn]
    have r := ok.tail b hb x.guard a c (side z b) act
    change b ≠ z + offset a.s at by'
    simp only [g, f, k, Tape.masks, mergeAt, y, if_neg bz, if_neg by']
    exact ⟨le b, r.maskMI, r.maskFD⟩
  have w := sh.mi_global (s:=window t) (f:=f) (k:=k) (g:=g)
    (fun i hi => (facts i hi).1)
    (fun i hi => (facts i hi).2.1) (fun i hi => (facts i hi).2.2)
  have eq : (window t).sup f = T.sources c (window t) := merge_sup hz hy _
  rw [eq] at w
  change mi H ((window t).sup g) _ ≤ _
  linarith only [w,kt,mul_le_mul_of_nonneg_right (window_size t) nn, nn, mul_nonneg (Nat.cast_nonneg t) nn]

end Local
end Amplify
