import Amplify.UTThick
import Amplify.UImage

/-! Rational approximants inside the source cone and all integer images.
The dense-family theorem accepts any prescribed uniform approximation
procedure. Its hypotheses on convergence contain no computability claims. -/
noncomputable section
namespace Amplify.U.CommonBit
open Classical Finset Filter Topology
variable {K J I : Type} {C : Set (Profile K)}

def castQ (x : J → ℚ) : J → ℝ := fun j => (x j:ℝ)
def improve (a z : Finset K → ℚ) (t : ℚ) : Finset K → ℚ := z + t • a
def radius (n : ℕ) : ℚ := 1 / (n + 1 : ℚ)

theorem cast_improve (a z : Finset K → ℚ) (t : ℚ) :
    castQ (improve a z t) = castQ z + (t:ℝ) • castQ a := by
  funext s
  simp [castQ,improve]

theorem radius_pos (n : ℕ) : 0 < (radius n:ℝ) := by unfold radius; positivity

theorem radius_limit : Tendsto (fun n => (radius n:ℝ)) atTop (𝓝 0) := by
  simpa [radius] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

theorem Corrects.mem {a : Finset K → ℚ} (c : Corrects a C) {h : Profile K} (hh : h ∈ C)
    {z : Finset K → ℚ} {t : ℚ} (ht : 0 < (t:ℝ)) (hz : z ∅ = 0)
    (small : ∀ s, |(z s:ℝ) - h s| ≤ (t:ℝ)) : castQ (improve a z t) ∈ C := by
  rw [cast_improve]
  exact c h hh t ht (castQ z) (by simp [castQ,hz]) small

theorem improve_limit (a : Finset K → ℚ) {h : Profile K}
    {z : ℕ → Finset K → ℚ} {t : ℕ → ℚ}
    (lim : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0))
    (small : ∀ n s, |(z n s:ℝ) - h s| ≤ (t n:ℝ)) :
    Tendsto (fun n => castQ (improve a (z n) (t n))) atTop (𝓝 h) := by
  apply tendsto_pi_nhds.mpr
  intro s
  have approx : Tendsto (fun n => (z n s:ℝ)) atTop (𝓝 (h s)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact small n s) lim
  simpa [improve,castQ] using approx.add (lim.mul_const (a s:ℝ))

theorem choose_approx {h : Profile K} (h0 : h ∅ = 0) (n : ℕ) :
    ∃ z : Finset K → ℚ, z ∅ = 0 ∧ ∀ s, |(z s:ℝ) - h s| ≤ (radius n:ℝ) := by
  have ht := radius_pos n
  have e : ∀ s, ∃ a : ℚ, h s - (radius n:ℝ) < (a:ℝ) ∧ (a:ℝ) < h s + (radius n:ℝ) :=
    fun _ => exists_rat_btwn (by linarith)
  choose a p q using e
  refine ⟨fun s => if s = ∅ then 0 else a s,if_pos rfl,?_⟩
  intro s
  by_cases hs : s = ∅
  · simp [hs,h0,ht.le]
  · simp only [if_neg hs,abs_le]
    constructor <;> linarith only [p s,q s]

variable [Fintype K]

theorem Cone.rational_sequence (c : Cone C) {h} (hh : h ∈ C) :
    ∃ v : ℕ → Finset K → ℚ, (∀ n, castQ (v n) ∈ C) ∧
      Tendsto (fun n => castQ (v n)) atTop (𝓝 h) := by
  obtain ⟨a,ha⟩ := thickening K
  choose z z0 small using choose_approx (c.normalized h hh)
  exact ⟨fun n => improve a (z n) (radius n),
    fun n => (ha C c).mem hh (radius_pos n) (z0 n) (small n),improve_limit a radius_limit small⟩

def applyQ (m : J → Form K) (z : Finset K → ℚ) : J → ℚ :=
  fun j => ∑ s, (m j s:ℚ) * z s

theorem applyQ_spec (m : J → Form K) (z : Finset K → ℚ) :
    castQ (applyQ m z) = imageAt m (castQ z) := by
  funext j
  simp [imageAt,castQ,applyQ,eval,Rat.cast_sum]

def rationalPoints (Y : Set (J → ℝ)) : Set (J → ℝ) := Y ∩ Set.range castQ

theorem image_density (c : Cone C) (m : J → Form K) :
    closure (rationalPoints (imageAt m '' C)) = closure (imageAt m '' C) := by
  apply Set.Subset.antisymm (closure_mono Set.inter_subset_left)
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨v,hv,lim⟩ := c.rational_sequence hh
  apply mem_closure_of_tendsto (((continuous_imageAt m).tendsto h).comp lim)
  exact Eventually.of_forall fun n => ⟨⟨_,hv n,rfl⟩,⟨_,applyQ_spec m (v n)⟩⟩

/-- Take any dense family in the source and any coordinatewise approximation
with known error. The same correction gives a dense family of rational image
points, indexed by the original family and the precision. -/
theorem Corrects.image_net {a : Finset K → ℚ} (c : Corrects a C)
    {d : I → Profile K} (inside : ∀ i, d i ∈ C) (dense : C ⊆ closure (Set.range d))
    {z : I → ℕ → Finset K → ℚ} (z0 : ∀ i n, z i n ∅ = 0)
    {t : ℕ → ℚ} (pos : ∀ n, 0 < (t n:ℝ)) (lim : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0))
    (small : ∀ i n s, |(z i n s:ℝ) - d i s| ≤ (t n:ℝ)) (m : J → Form K) :
    closure (Set.range (fun p : I × ℕ =>
      castQ (applyQ m (improve a (z p.1 p.2) (t p.2))))) =
    closure (imageAt m '' C) := by
  let D := Set.range (fun p : I × ℕ => castQ (applyQ m (improve a (z p.1 p.2) (t p.2))))
  apply Set.Subset.antisymm
  · apply closure_mono
    rintro _ ⟨⟨i,n⟩,rfl⟩
    exact ⟨_,c.mem (inside i) (pos n) (z0 i n) (small i n),(applyQ_spec m _).symm⟩
  · refine closure_minimal (Set.image_subset_iff.mpr (dense.trans ?_)) isClosed_closure
    refine closure_minimal (t:=imageAt m ⁻¹' closure D) ?_
      (isClosed_closure.preimage (continuous_imageAt m))
    rintro _ ⟨i,rfl⟩
    have h := ((continuous_imageAt m).tendsto (d i)).comp (improve_limit a lim (small i))
    exact mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨(i,n),applyQ_spec m _⟩)

end Amplify.U.CommonBit
