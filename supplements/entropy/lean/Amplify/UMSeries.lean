import Amplify.UMPartial
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite-dimensional positive sums stay in the finite conic hull.
Choose basis terms already present with unit coefficient. Their coefficient
slack absorbs the small signed residual in the span of all terms. -/
noncomputable section
namespace Amplify.U.Hull
open Classical Finset Filter Topology Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {S : Set E} {x : E}

theorem of_sum_limit {I K : Type} (f : I → E) (hf : ∀ i, Hull S (f i))
    (l : Filter K) [l.NeBot] (s : K → Finset I) (cover : ∀ i, ∀ᶠ k in l, i ∈ s k)
    (hlim : Tendsto (fun k => ∑ i ∈ s k, f i) l (𝓝 x)) : Hull S x := by
  let P := Submodule.span ℝ (Set.range f)
  have hP : ∀ i, f i ∈ P := fun i => Submodule.subset_span ⟨i,rfl⟩
  have hsum : ∀ k, ∑ i ∈ s k, f i ∈ P := fun _ => P.sum_mem (fun i _ => hP i)
  have hx : x ∈ P := P.closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall hsum)
  let g : I → P := fun i => ⟨f i,hP i⟩
  have hspan : Submodule.span ℝ (Set.range g) = ⊤ :=
    (P.span_range_subtype_eq_top_iff hP).mpr rfl
  obtain ⟨κ,a,inj,span,indep⟩ := exists_linearIndependent' ℝ g
  let b := Basis.mk indep (by rw [span,hspan])
  letI : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  let r : K → P := fun k => ⟨x - ∑ i ∈ s k, f i, P.sub_mem hx (hsum k)⟩
  have hr : Tendsto r l (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun k => x - ∑ i ∈ s k, f i) l (𝓝 (0:E))
    simpa only [sub_self] using hlim.const_sub x
  have hgood : ∀ᶠ k in l, ∀ j : κ, a j ∈ s k ∧ -1 < b.repr (r k) j := by
    refine eventually_all.mpr fun j => (cover (a j)).and ?_
    have hj : Tendsto (fun k => b.coord j (r k)) l (𝓝 0) := by
      simpa only [map_zero] using
        ((b.coord j).continuous_of_finiteDimensional.tendsto 0).comp hr
    exact hj.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))
  obtain ⟨k,hk⟩ := hgood.exists
  have hsub : univ.image a ⊆ s k := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (hk j).1
  have he : ∑ j, b.repr (r k) j • f (a j) = x - ∑ i ∈ s k, f i := by
    have hh := congrArg P.subtype (b.sum_repr (r k))
    simp only [map_sum,map_smul,b,Basis.mk_apply] at hh
    exact hh
  have hsplit : ∑ i ∈ s k \ univ.image a, f i + ∑ j, (1+b.repr (r k) j) • f (a j) = x := by
    simp only [add_smul,one_smul,sum_add_distrib]
    rw [← add_assoc, ← sum_image inj.injOn,sum_sdiff hsub,he,add_sub_cancel]
  rw [← hsplit]
  refine .add (Tree.hull_sum _ _ (fun i _ => hf i)) (Tree.hull_sum _ _ (fun j _ => ?_))
  exact .scale _ (by linarith only [(hk j).2]) (hf (a j))

theorem of_hasSum {I : Type} (f : I → E) (hf : ∀ i, Hull S (f i))
    (h : HasSum f x) : Hull S x :=
  of_sum_limit f hf atTop id (fun i => by
    filter_upwards [eventually_ge_atTop ({i}:Finset I)] with s hs
    exact hs (mem_singleton_self i)) h

theorem of_increments (p : ℕ → E) (h₀ : p 0 = 0)
    (hi : ∀ n, Hull S (p (n+1) - p n)) (hlim : Tendsto p atTop (𝓝 x)) :
    Hull S x := by
  apply of_sum_limit (fun n => p (n+1) - p n) hi atTop range
  · exact fun i => by simpa only [mem_range] using eventually_gt_atTop i
  · simpa only [sum_range_sub,h₀,sub_zero]

end Amplify.U.Hull
