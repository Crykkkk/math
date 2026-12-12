import Amplify.Shannon
/-! Correlation estimates used to transport information along the tape. -/
noncomputable section
namespace Amplify
open Finset
variable {L ι : Type} [SemilatticeSup L] [OrderBot L]
variable {h : L → ℝ} {f g k : ι → L} {s : Finset ι}
def tc (h : L → ℝ) (s : Finset ι) (f : ι → L) :=
  (∑ i ∈ s, h (f i)) - h (s.sup f)

theorem sup_pair (s : Finset ι) (f g : ι → L) :
    s.sup (fun i => f i ⊔ g i) = s.sup f ⊔ s.sup g :=
  Finset.sup_sup (s:=s) (f:=f) (g:=g)

theorem sup_mono_on (e : ∀ i ∈ s, f i ≤ g i) :
    s.sup f ≤ s.sup g :=
  Finset.sup_le fun i h => (e i h).trans (Finset.le_sup h)

theorem sum_bound {f : ι → ℝ} {a : ℝ} (e : ∀ i ∈ s, f i ≤ a) :
    ∑ i ∈ s, f i ≤ (s.card : ℝ)*a := by
  simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul f a e

namespace Shannon
variable (sh : Shannon h)
include sh

theorem tc_nonneg (s : Finset ι) (f : ι → L) : 0 ≤ tc h s f := by
  classical
  unfold tc
  induction s using Finset.induction_on with
  | empty => simp [sh.empty]
  | @insert i s hi ih =>
    rw [sum_insert hi, sup_insert]
    linarith [sh.subadd (f i) (s.sup f)]

theorem tc_mono (e : ∀ i ∈ s, f i ≤ g i) : tc h s f ≤ tc h s g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tc]
  | @insert i s hi ih =>
    have r : ∀ j ∈ s, f j ≤ g j := fun j hj => e j (mem_insert_of_mem hj)
    have q := sh.mi_mono (e i (mem_insert_self i s)) (sup_mono_on r)
    have t := ih r
    unfold tc at *
    rw [sum_insert hi, sum_insert hi, sup_insert, sup_insert]
    unfold mi at q
    linarith

theorem tc_grow (s : Finset ι) (f g : ι → L) :
    tc h s (fun i => f i ⊔ g i) ≤ tc h s f + ∑ i ∈ s, condH h (g i) (f i) := by
  have t := sh.mono (le_sup_left : s.sup f ≤ s.sup f ⊔ s.sup g)
  unfold tc condH
  rw [sup_pair, sum_sub_distrib]
  simp_rw [sup_comm (g _) (f _)]
  linarith

theorem mi_sum (s : Finset ι) (f g : ι → L) :
    mi h (s.sup f) (s.sup g) ≤
     (∑ i ∈ s, mi h (f i) (g i)) + tc h s (fun i => f i ⊔ g i) := by
  have a := sh.tc_nonneg s f
  have b := sh.tc_nonneg s g
  unfold tc at *
  unfold mi
  rw [sup_pair, sum_sub_distrib, sum_add_distrib]
  linarith

theorem mi_global {α β : ℝ}
    (e : ∀ i ∈ s, f i ≤ k i)
    (localMI : ∀ i ∈ s, mi h (g i) (f i) ≤ α)
    (localFD : ∀ i ∈ s, condH h (g i) (k i) ≤ β) :
    mi h (s.sup g) (s.sup f) ≤ tc h s k + (s.card:ℝ)*α + (s.card:ℝ)*β := by
  have t := sh.mi_sum s g f
  have l := sh.tc_mono (s:=s) (f:=fun i => g i ⊔ f i) (g:=fun i => k i ⊔ g i)
    fun i hi => sup_le le_sup_right ((e i hi).trans le_sup_left)
  have a := sum_bound (s:=s) (f:=fun i => mi h (g i) (f i)) localMI
  have b := sum_bound (s:=s) (f:=fun i => condH h (g i) (k i)) localFD
  linarith [sh.tc_grow s k g]

end Shannon

section
variable [DecidableEq ι]

/-- Merge two sites at the first one's index. -/
def mergeAt (a b : ι) (f : ι → L) (i : ι) : L :=
  if i = a then f a ⊔ f b else if i = b then ⊥ else f i

theorem merge_sup {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (f : ι → L) :
    s.sup (mergeAt a b f) = s.sup f := by
  have hu : f a ⊔ f b ≤ s.sup (mergeAt a b f) := by
    simpa [mergeAt] using (Finset.le_sup (f:=mergeAt a b f) ha)
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro i hi
    unfold mergeAt
    split
    · exact sup_le (le_sup ha) (le_sup hb)
    split
    · exact bot_le
    · exact le_sup hi
  refine Finset.sup_le ?_
  intro i hi
  by_cases ia : i = a
  · rw [ia]; exact le_sup_left.trans hu
  by_cases ib : i = b
  · rw [ib]; exact le_sup_right.trans hu
  simpa [mergeAt, ia, ib] using (Finset.le_sup (f:=mergeAt a b f) hi)

theorem Shannon.merge_tc (sh : Shannon h) {a b : ι} (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) (f : ι → L) : tc h s (mergeAt a b f) ≤ tc h s f := by
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
  have rest : (∑ i ∈ (s.erase a).erase b, h (mergeAt a b f i)) =
      ∑ i ∈ (s.erase a).erase b, h (f i) := by
    refine sum_congr rfl ?_
    intro i hi
    have ⟨nb,ha'⟩ := mem_erase.mp hi
    have na := (mem_erase.mp ha').1
    simp [mergeAt, na, nb]
  unfold tc
  rw [merge_sup ha hb f]
  rw [← add_sum_erase s _ ha, ← add_sum_erase (s.erase a) _ hb', rest]
  rw [← add_sum_erase s _ ha, ← add_sum_erase (s.erase a) _ hb']
  simp only [mergeAt, if_pos, if_neg hne.symm, sh.empty]
  linarith [sh.subadd (f a) (f b)]

end
end Amplify
