import Amplify.FixedRectConcrete

/-! Three cyclic placements with independently selected source controls.
All slots use the same active interval. A stationary step merges the head
with itself, so both central mask estimates use only that single site. -/
noncomputable section
namespace Amplify.UT
open Finset
open Fixed.Rect (Reads Delivery tc_reindex column_tc placement)

abbrev Col := Fin 3
variable {L : Type} [SemilatticeSup L] [OrderBot L] {k l m : ℕ}
    {H : L → ℝ} {δ : ℝ}

structure Move (L : Type) (k l : ℕ) where
  src : Col → Fin k → Col
  dst : Col → Fin l → Col
  src_inj : ∀ c, Function.Injective (src c)
  src_rot : ∀ i, Function.Bijective (fun c => src c i)
  dst_rot : ∀ j, Function.Bijective (fun c => dst c j)
  sites : Finset ℤ
  h : ℤ
  y : ℤ
  oldMem : h ∈ sites
  newMem : y ∈ sites
  frame : ℤ → Col → L
  packet : ℤ → L
  old : Fin k → Col → L
  next : Fin l → Col → L
  mask : Col → ℤ → L
  guard : Col → L

namespace Move
variable (r : Move L k l)

def frames (t : ℤ) := univ.sup (r.frame t)
def cells (c : Col) := r.sites.sup (fun t => r.frame t c)
def srcAt (c : Col) (t : ℤ) := univ.sup (r.frame t ∘ r.src c)
def X (c : Col) := r.frame r.h ∘ r.src c
def U (c : Col) := r.cells ∘ r.src c
def E (c : Col) (i : Fin k) := r.old i (r.src c i)
def Y (c : Col) (j : Fin l) := r.frame r.y (r.dst c j)
def F (c : Col) (j : Fin l) := r.next j (r.dst c j)
def G (c : Col) := r.sites.sup (r.mask c)
def bits (H : L → ℝ) (i : Fin k) (c : Col) := condH H (r.frame r.h c) (r.old i c)
def targetBits (H : L → ℝ) (j : Fin l) (c : Col) :=
  condH H (r.frame r.y c) (r.next j c)
def before (H : L → ℝ) (i : Fin k) := ∑ c, r.bits H i c
def after (H : L → ℝ) (j : Fin l) := ∑ c, r.targetBits H j c

/-- The numerical error assumptions are a TC bound between positions,
a TC bound within each position, two mask conditions per block, one
decoder, and individual readouts in the source and delivery lists. -/
structure Local (H : L → ℝ) (δ : ℝ) (m : ℕ) : Prop where
  size : r.sites.card ≤ m
  full : ∀ t ∈ r.sites, r.frames t ≤ r.packet t
  spatial : tc H r.sites r.packet ≤ m * δ
  within : ∀ t ∈ r.sites, tc H univ (r.frame t) ≤ δ
  source : ∀ i c, Reads H δ (3*m) (r.old i c) (r.cells c)
  covered : ∀ c, r.guard c ≤ univ.sup (r.E c)
  skip : r.h ≠ r.y → ∀ c, r.mask c r.y = ⊥
  central : ∀ c, mi H (r.mask c r.h) (r.srcAt c r.h ⊔ r.srcAt c r.y) ≤ δ ∧
    condH H (r.mask c r.h) (r.frames r.h ⊔ r.frames r.y) ≤ δ
  side : ∀ c t, t ∈ r.sites → t ≠ r.h → t ≠ r.y →
    mi H (r.mask c t) (r.srcAt c t) ≤ δ ∧ condH H (r.mask c t) (r.frames t) ≤ δ
  decoder : ∀ c, condH H (univ.sup (r.X c))
    (r.guard c ⊔ r.mask c r.h ⊔ univ.sup (r.Y c)) ≤ δ
  delivery : ∀ c, Delivery H δ m k (univ.sup (r.E c) ⊔ r.G c) (r.F c)

theorem srcAt_le (c : Col) (t : ℤ) : r.srcAt c t ≤ r.frames t :=
  Finset.sup_le (fun i _ => le_sup (f:=r.frame t) (mem_univ (r.src c i)))

theorem srcAt_join (c : Col) : r.sites.sup (r.srcAt c) = univ.sup (r.U c) :=
  Finset.sup_comm r.sites univ (fun t => r.frame t ∘ r.src c)

theorem head_le (c : Col) (i : Fin k) : r.X c i ≤ r.U c i :=
  le_sup (f:=fun t => r.frame t (r.src c i)) r.oldMem

namespace Local
variable {r} (a : r.Local H δ m) (sh : Shannon H) (nn : 0 ≤ δ)
include a
theorem positive : 1 ≤ m :=
  (Finset.card_pos.mpr ⟨_,r.oldMem⟩).trans_le a.size

include sh nn

theorem source_tc (c : Col) : tc H univ (r.U c) ≤ 2 * m * δ := by
  have h := tc_reindex sh (r.src_inj c) r.cells
  have hc : tc H univ r.cells ≤
      (∑ t ∈ r.sites, tc H univ (r.frame t)) + tc H r.sites r.frames :=
    column_tc sh r.sites univ r.frame
  have ht := (sh.tc_mono a.full).trans a.spatial
  have hw := sum_bound (s:=r.sites) (f:=fun t => tc H univ (r.frame t)) a.within
  have hsize := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr a.size) nn
  unfold U
  linarith only [h,hc,ht,hw,hsize]

theorem mask_mi (c : Col) : mi H (r.G c) (univ.sup (r.U c)) ≤ 4 * m * δ := by
  let f := mergeAt r.h r.y (r.srcAt c)
  let b := mergeAt r.h r.y r.frames
  have ht : tc H r.sites b ≤ m * δ := by
    refine le_trans ?_ ((sh.tc_mono a.full).trans a.spatial)
    by_cases d : r.h = r.y
    · have e : b = r.frames := by
        funext z
        by_cases eq : z = r.y <;> simp [b,mergeAt,d,eq]
      rw [e]
    exact sh.merge_tc r.oldMem r.newMem d _
  have aux (t : ℤ) (h : t ∈ r.sites) :
      f t ≤ b t ∧ mi H (r.mask c t) (f t) ≤ δ ∧ condH H (r.mask c t) (b t) ≤ δ := by
    by_cases ho : t = r.h
    · subst t
      simp only [f,b,mergeAt,if_pos]
      exact ⟨sup_le_sup (r.srcAt_le c _) (r.srcAt_le c _),a.central c⟩
    by_cases hn : t = r.y
    · subst t
      simp [f,b,mergeAt,ho,a.skip (Ne.symm ho),mi,condH,sh.empty,nn]
    simp only [f,b,mergeAt,if_neg ho,if_neg hn]
    exact ⟨r.srcAt_le c t,a.side c t h ho hn⟩
  have hs := sh.mi_global (s:=r.sites) (f:=f) (g:=r.mask c) (k:=b)
    (fun i hi => (aux i hi).1) (fun i hi => (aux i hi).2.1) (fun i hi => (aux i hi).2.2)
  have hf : r.sites.sup f = univ.sup (r.U c) :=
    (merge_sup r.oldMem r.newMem _).trans (r.srcAt_join c)
  rw [hf] at hs
  have hsize := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr a.size) nn
  unfold G
  linarith only [hs,ht,hsize,mul_nonneg (Nat.cast_nonneg m) nn]

theorem per_placement (c : Col) :
    ∑ i, r.bits H i (r.src c i) ≤ (∑ j, r.targetBits H j (r.dst c j)) +
      (7 + 7*(k:ℝ) + 4*l) * m * δ := by
  have hmask : r.mask c r.h ≤ r.G c := le_sup r.oldMem
  have hdec := sh.charge (a.decoder c) (sup_le_sup (sup_le_sup (a.covered c) hmask) le_rfl)
  exact placement sh nn a.positive (r.X c) (r.E c) (r.U c) (r.Y c) (r.F c) (r.G c)
    (r.head_le c) (a.source_tc sh nn c) (fun i => a.source i _) (a.mask_mi sh nn c)
    hdec (a.delivery c)

theorem cyclic :
    (∑ i, r.before H i) ≤ (∑ j, r.after H j) + 3 * (7 + 7*(k:ℝ) + 4*l) * m * δ := by
  have ht := sum_le_sum (s:=univ) (fun c _ => a.per_placement sh nn c)
  have rot {n : ℕ} (g : Col → Fin n → Col)
      (b : ∀ i, Function.Bijective (fun c => g c i)) (q : Fin n → Col → ℝ) :
      ∑ c, ∑ i, q i (g c i) = ∑ i, ∑ c, q i c := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp (Equiv.ofBijective _ (b i)) (q i)
  rw [rot r.src r.src_rot (r.bits H),sum_add_distrib,
    rot r.dst r.dst_rot (r.targetBits H),sum_const,card_univ] at ht
  simp only [Col,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  unfold before after
  linarith only [ht]

/-- R1. Simultaneous targets may repeat as configurations, but the
columns used by their slots in a placement are pairwise distinct. -/
theorem R1 (hk : k ≤ 3) (hl : l ≤ 3) :
    (∑ i, r.before H i) ≤ (∑ j, r.after H j) + (m:ℝ) * (4096 * δ) := by
  have hc : 3 * (7 + 7*(k:ℝ) + 4*l) ≤ 4096 := by
    have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
    have hl' : (l:ℝ) ≤ 3 := by exact_mod_cast hl
    linarith only [hk',hl']
  have ha := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg m) nn)
  linarith only [a.cyclic sh nn,ha]

end Local
end Move
end Amplify.UT
