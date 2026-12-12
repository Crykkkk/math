import Amplify.FixedRectEntropy

/-! Seventeen cyclic placements of a rectangular transition on a common
active interval. The head pair is merged for the central mask. All other
positions supply one joint mask each. Bounds are local to the active sites
and the numbers of slots, independent of the horizon. -/
noncomputable section
namespace Amplify.Fixed.Rect
open Finset
abbrev Column := Fin 17

variable {L : Type} [SemilatticeSup L] [OrderBot L] {k l m : ℕ}
    {H : L → ℝ} {δ : ℝ}

/-- Distinct source and destination slots with arbitrary fixed offsets.
Translating the offsets by each column gives all placements. -/
structure Pattern (k l : ℕ) where
  left : Fin k → Column
  right : Fin l → Column
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  apart : ∀ i j, left i ≠ right j

def consecutive (k l : ℕ) (h : k+l ≤ 17) : Pattern k l where
  left i := ⟨i.val,by omega⟩
  right j := ⟨k+j.val,by omega⟩
  left_inj := fun _ _ h => Fin.ext (congrArg (fun u : Column => u.val) h)
  right_inj := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (fun u : Column => u.val) h))
  apart := by
    intro i j he
    have h' : i.val = k+j.val := congrArg (fun u : Column => u.val) he
    omega

def Pattern.src (p : Pattern k l) (c : Column) (i : Fin k) := c + p.left i
def Pattern.dst (p : Pattern k l) (c : Column) (j : Fin l) := c + p.right j

theorem Pattern.src_inj (p : Pattern k l) (c : Column) : Function.Injective (p.src c) :=
  fun _ _ h => p.left_inj (add_left_cancel h)
theorem Pattern.dst_inj (p : Pattern k l) (c : Column) : Function.Injective (p.dst c) :=
  fun _ _ h => p.right_inj (add_left_cancel h)
theorem Pattern.separate (p : Pattern k l) (c : Column) (i : Fin k) (j : Fin l) :
    p.src c i ≠ p.dst c j := fun h => p.apart i j (add_left_cancel h)

theorem rotate_sources (p : Pattern k l) (b : Column → ℝ) :
    ∑ c, ∑ i, b (p.src c i) = (k:ℝ) * ∑ c, b c := by
  rw [sum_comm]
  have he (i : Fin k) : ∑ c, b (p.src c i) = ∑ c, b c :=
    Equiv.sum_comp (Equiv.addRight (p.left i)) b
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem rotate_destinations (p : Pattern k l) (b : Fin l → Column → ℝ) :
    ∑ c, ∑ j, b j (p.dst c j) = ∑ j, ∑ c, b j c := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addRight (p.right j)) (b j)

/-- A move uses one geometry and one frame array for *all* placements.
The destination family can assign a different evidence to each slot. -/
structure Move (L : Type) (k l : ℕ) where
  pat : Pattern k l
  sites : Finset ℤ
  h : ℤ
  y : ℤ
  oldMem : h ∈ sites
  newMem : y ∈ sites
  diff : h ≠ y
  frame : ℤ → Column → L
  packet : ℤ → L
  old : Column → L
  next : Fin l → Column → L
  mask : Column → ℤ → L
  guard : Column → L

namespace Move
variable (r : Move L k l)

def frames (t : ℤ) := univ.sup (r.frame t)
def cells (c : Column) := r.sites.sup (fun t => r.frame t c)
def srcAt (c : Column) (t : ℤ) := univ.sup (r.frame t ∘ r.pat.src c)
def X (c : Column) := r.frame r.h ∘ r.pat.src c
def U (c : Column) := r.cells ∘ r.pat.src c
def E (c : Column) := r.old ∘ r.pat.src c
def Y (c : Column) (j : Fin l) := r.frame r.y (r.pat.dst c j)
def F (c : Column) (j : Fin l) := r.next j (r.pat.dst c j)
def G (c : Column) := r.sites.sup (r.mask c)
def bits (H : L → ℝ) (c : Column) := condH H (r.frame r.h c) (r.old c)
def targetBits (H : L → ℝ) (j : Fin l) (c : Column) :=
  condH H (r.frame r.y c) (r.next j c)
def before (H : L → ℝ) := ∑ c, r.bits H c
def after (H : L → ℝ) (j : Fin l) := ∑ c, r.targetBits H j c

/-- The numerical error assumptions are a TC bound between positions,
a TC bound within each position, two mask conditions per block, one
decoder, and individual readouts in the source and delivery lists. -/
structure Local (H : L → ℝ) (δ : ℝ) (m : ℕ) : Prop where
  size : r.sites.card ≤ m
  full : ∀ t ∈ r.sites, r.frames t ≤ r.packet t
  spatial : tc H r.sites r.packet ≤ m * δ
  within : ∀ t ∈ r.sites, tc H univ (r.frame t) ≤ δ
  source : ∀ c, Reads H δ (3*m) (r.old c) (r.cells c)
  covered : ∀ c, r.guard c ≤ univ.sup (r.E c)
  skip : ∀ c, r.mask c r.y = ⊥
  central : ∀ c, mi H (r.mask c r.h) (r.srcAt c r.h ⊔ r.srcAt c r.y) ≤ δ ∧
    condH H (r.mask c r.h) (r.frames r.h ⊔ r.frames r.y) ≤ δ
  side : ∀ c t, t ∈ r.sites → t ≠ r.h → t ≠ r.y →
    mi H (r.mask c t) (r.srcAt c t) ≤ δ ∧ condH H (r.mask c t) (r.frames t) ≤ δ
  decoder : ∀ c, condH H (univ.sup (r.X c))
    (r.guard c ⊔ r.mask c r.h ⊔ univ.sup (r.Y c)) ≤ δ
  delivery : ∀ c, Delivery H δ m k (univ.sup (r.E c) ⊔ r.G c) (r.F c)

theorem srcAt_le (c : Column) (t : ℤ) : r.srcAt c t ≤ r.frames t :=
  Finset.sup_le (fun i _ => le_sup (f:=r.frame t) (mem_univ (r.pat.src c i)))

theorem srcAt_join (c : Column) : r.sites.sup (r.srcAt c) = univ.sup (r.U c) :=
  Finset.sup_comm r.sites univ (fun t => r.frame t ∘ r.pat.src c)

theorem head_le (c : Column) (i : Fin k) : r.X c i ≤ r.U c i :=
  le_sup (f:=fun t => r.frame t (r.pat.src c i)) r.oldMem

namespace Local
variable {r} (a : r.Local H δ m) (sh : Shannon H) (nn : 0 ≤ δ)
include a
theorem positive : 1 ≤ m :=
  (Finset.card_pos.mpr ⟨_,r.oldMem⟩).trans_le a.size

include sh nn

theorem source_tc (c : Column) : tc H univ (r.U c) ≤ 2 * m * δ := by
  have h := tc_reindex sh (r.pat.src_inj c) r.cells
  have hc : tc H univ r.cells ≤
      (∑ t ∈ r.sites, tc H univ (r.frame t)) + tc H r.sites r.frames :=
    column_tc sh r.sites univ r.frame
  have ht := (sh.tc_mono a.full).trans a.spatial
  have hw := sum_bound (s:=r.sites) (f:=fun t => tc H univ (r.frame t)) a.within
  have hsize := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr a.size) nn
  unfold U
  linarith only [h,hc,ht,hw,hsize]

theorem mask_mi (c : Column) : mi H (r.G c) (univ.sup (r.U c)) ≤ 4 * m * δ := by
  let f := mergeAt r.h r.y (r.srcAt c)
  let b := mergeAt r.h r.y r.frames
  have ht : tc H r.sites b ≤ m * δ :=
    (sh.merge_tc r.oldMem r.newMem r.diff _).trans ((sh.tc_mono a.full).trans a.spatial)
  have aux (t : ℤ) (h : t ∈ r.sites) :
      f t ≤ b t ∧ mi H (r.mask c t) (f t) ≤ δ ∧ condH H (r.mask c t) (b t) ≤ δ := by
    by_cases ho : t = r.h
    · subst t
      simp only [f,b,mergeAt,if_pos]
      exact ⟨sup_le_sup (r.srcAt_le c _) (r.srcAt_le c _),a.central c⟩
    by_cases hn : t = r.y
    · subst t
      simp [f,b,mergeAt,r.diff.symm,a.skip,mi,condH,sh.empty,nn]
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

theorem per_placement (c : Column) :
    ∑ i, r.bits H (r.pat.src c i) ≤ (∑ j, r.targetBits H j (r.pat.dst c j)) +
      (7 + 7*(k:ℝ) + 4*l) * m * δ := by
  have hmask : r.mask c r.h ≤ r.G c := le_sup r.oldMem
  have hdec := sh.charge (a.decoder c) (sup_le_sup (sup_le_sup (a.covered c) hmask) le_rfl)
  exact placement sh nn a.positive (r.X c) (r.E c) (r.U c) (r.Y c) (r.F c) (r.G c)
    (r.head_le c) (a.source_tc sh nn c) (fun i => a.source _) (a.mask_mi sh nn c)
    hdec (a.delivery c)

theorem cyclic :
    (k:ℝ) * r.before H ≤ (∑ j, r.after H j) + 17 * (7 + 7*(k:ℝ) + 4*l) * m * δ := by
  have ht := sum_le_sum (s:=univ) (fun c _ => a.per_placement sh nn c)
  rw [rotate_sources r.pat (r.bits H),sum_add_distrib,
    rotate_destinations r.pat (r.targetBits H),sum_const,card_univ] at ht
  simp only [Column,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  unfold before after
  linarith only [ht]

/-- R1. Simultaneous targets may repeat as configurations, but the
columns used by their slots in a placement are pairwise distinct. -/
theorem R1 (hk : k ≤ 4) (hl : l ≤ 16) :
    (k:ℝ) * r.before H ≤ (∑ j, r.after H j) + (m:ℝ) * (4096 * δ) := by
  have hc : 17 * (7 + 7*(k:ℝ) + 4*l) ≤ 4096 := by
    have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    have hl' : (l:ℝ) ≤ 16 := by exact_mod_cast hl
    linarith only [hk',hl']
  have ha := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg m) nn)
  linarith only [a.cyclic sh nn,ha]

end Local
end Move
end Amplify.Fixed.Rect
