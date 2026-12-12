import Amplify.UTDensity

/-! Generator-level versions of the rational density theorem. -/
noncomputable section
namespace Amplify.U.CommonBit
open Classical Filter Topology
variable {K J I : Type} [Fintype K] {S V : Set (Profile K)}

private theorem map_incl (m : J → Form K) {D : Set (J → ℝ)}
    (ok : ∀ x ∈ V, imageAt m x ∈ closedCone D) :
    closedCone V ⊆ (imageAt m) ⁻¹' closedCone D := by
  refine closure_minimal ?_ (isClosed_closure.preimage (continuous_imageAt m))
  intro x hx
  change Hull V x at hx
  change imageAt m x ∈ closedCone D
  induction hx with
  | zero => rw [imageAt_zero]; exact closedCone.zero _
  | basic e => exact ok _ e
  | add _ _ p q => rw [imageAt_add]; exact closedCone.add p q
  | scale _ c _ p => rw [imageAt_smul]; exact closedCone.scale c p

private theorem lift_incl (m : J → Form K) {D : Set (J → ℝ)}
    (ok : D ⊆ imageAt m '' closedCone S) :
    closedCone D ⊆ closure (imageAt m '' closedCone S) := by
  apply closure_mono
  intro x hx
  change Hull D x at hx
  induction hx with
  | zero => exact ⟨0,closedCone.zero _,imageAt_zero _⟩
  | basic e => exact ok e
  | add _ _ p q =>
    obtain ⟨g,hg,rfl⟩ := p
    obtain ⟨h,hh,rfl⟩ := q
    exact ⟨_,closedCone.add hg hh,imageAt_add _ _ _⟩
  | scale c hc _ p =>
    obtain ⟨g,hg,rfl⟩ := p
    exact ⟨_,closedCone.scale hc hg,imageAt_smul _ _ _⟩

theorem image_generators (sub : V ⊆ closedCone S) (dense : S ⊆ closedCone V)
    (m : J → Form K) :
    closure (imageAt m '' closedCone S) = closedCone (imageAt m '' V) := by
  apply Set.Subset.antisymm _ (lift_incl m (Set.image_mono sub))
  refine closure_minimal (Set.image_subset_iff.mpr (map_incl m ?_)) isClosed_closure
  have h : closedCone V ⊆ imageAt m ⁻¹' closedCone (imageAt m '' V) :=
    map_incl m (fun x hx => closedCone.basic ⟨x,hx,rfl⟩)
  exact fun x hx => h (dense hx)

theorem entropy_generators (sub : V ⊆ entropyCone K) (dense : entropyRaw K ⊆ closedCone V)
    (m : J → Form K) :
    closure (imageAt m '' entropyCone K) = closedCone (imageAt m '' V) :=
  image_generators sub dense m

theorem rank_generators {k : Type} [Field k]
    (sub : V ⊆ rankCone K k) (dense : rankRaw K k ⊆ closedCone V) (m : J → Form K) :
    closure (imageAt m '' rankCone K k) = closedCone (imageAt m '' V) :=
  image_generators sub dense m

theorem Corrects.generators {a : Finset K → ℚ} (c : Corrects a (closedCone S))
    {d : I → Profile K} (inside : ∀ i, d i ∈ closedCone S) (dense : S ⊆ closure (Set.range d))
    {z : I → ℕ → Finset K → ℚ} (z0 : ∀ i n, z i n ∅ = 0)
    {t : ℕ → ℚ} (pos : ∀ n, 0 < (t n:ℝ)) (lim : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0))
    (small : ∀ i n s, |(z i n s:ℝ) - d i s| ≤ (t n:ℝ)) (m : J → Form K) :
    closure (imageAt m '' closedCone S) =
      closedCone (Set.range (fun p : I × ℕ =>
        castQ (applyQ m (improve a (z p.1 p.2) (t p.2))))) := by
  let v := fun p : I × ℕ => castQ (improve a (z p.1 p.2) (t p.2))
  have sub : Set.range v ⊆ closedCone S := by
    rintro _ ⟨⟨i,n⟩,rfl⟩
    exact c.mem (inside i) (pos n) (z0 i n) (small i n)
  have gen : S ⊆ closedCone (Set.range v) := by
    refine dense.trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨i,rfl⟩
    apply mem_closure_of_tendsto (improve_limit a lim (small i))
    exact Eventually.of_forall fun n => Hull.basic ⟨(i,n),rfl⟩
  rw [image_generators sub gen m,← Set.range_comp]
  simp only [v,Function.comp_def,applyQ_spec]

end Amplify.U.CommonBit
