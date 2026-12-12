import Amplify.UMData

/-! A relative unit ball with a rational center for every cone of rational
generators. First project rationally onto their rational span. For each
column, translate the entire symmetric column segment into the finite
hull. The sum of these translating vectors works as a common center. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type} {S : Set (J → ℝ)}

private def liftQ (x : J → ℚ) : J → ℝ := fun j => (x j : ℝ)
private def space (S : Set (J → ℝ)) : Submodule ℚ (J → ℚ) :=
  Submodule.span ℚ {x | liftQ x ∈ S}

private theorem segment {x : J → ℚ} (h : x ∈ space S) :
    ∃ a : J → ℚ, ∀ t : ℝ, |t| ≤ 1 → Hull S (liftQ a + t • liftQ x) := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    refine ⟨x,?_⟩
    intro t ht
    have eq : liftQ x + t • liftQ x = (1+t) • liftQ x := by rw [add_smul,one_smul]
    rw [eq]
    exact .scale _ (by linarith only [(abs_le.mp ht).1]) (.basic hx)
  | zero =>
    refine ⟨0,?_⟩
    intro t _
    have eq : liftQ (0 : J → ℚ) = 0 := by ext; simp [liftQ]
    rw [eq,smul_zero,add_zero]
    exact .zero
  | add x y _ _ hx hy =>
    obtain ⟨a,p⟩ := hx
    obtain ⟨b,q⟩ := hy
    refine ⟨a+b,?_⟩
    intro t ht
    have eq : liftQ (a+b) + t • liftQ (x+y) =
        (liftQ a + t • liftQ x) + (liftQ b + t • liftQ y) := by
      ext; simp [liftQ]; ring
    rw [eq]
    exact .add (p t ht) (q t ht)
  | smul c x _ hx =>
    obtain ⟨a,p⟩ := hx
    rcases le_total 0 c with h|h
    · refine ⟨c • a,?_⟩
      intro t ht
      have eq : liftQ (c • a) + t • liftQ (c • x) =
          (c:ℝ) • (liftQ a + t • liftQ x) := by
        ext; simp [liftQ]; ring
      rw [eq]
      exact .scale _ (by exact_mod_cast h) (p t ht)
    · refine ⟨(-c) • a,?_⟩
      intro t ht
      have eq : liftQ ((-c) • a) + t • liftQ (c • x) =
          (-(c:ℝ)) • (liftQ a + (-t) • liftQ x) := by
        ext; simp [liftQ]; ring
      rw [eq]
      exact .scale _ (neg_nonneg.mpr (by exact_mod_cast h)) (p (-t) (by rwa [abs_neg]))

private theorem hullSum (w : J → J → ℝ) (h : ∀ j, Hull S (w j)) (s : Finset J) :
    Hull S (∑ j ∈ s, w j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | insert j s hjs ih => rw [sum_insert hjs]; exact .add (h j) ih

variable [Fintype J]

private def mat (p : (J → ℚ) →ₗ[ℚ] (J → ℚ)) (i j : J) : ℚ :=
  p (Pi.single j 1) i

private theorem expand (p : (J → ℚ) →ₗ[ℚ] (J → ℚ)) (y : J → ℝ) :
    proj (mat p) y = ∑ j, y j • liftQ (p (Pi.single j 1)) := by
  funext i
  rw [proj_apply,Finset.sum_apply]
  exact sum_congr rfl (fun j _ => mul_comm _ _)

private theorem cast_proj (p : (J → ℚ) →ₗ[ℚ] (J → ℚ)) (x : J → ℚ) :
    proj (mat p) (liftQ x) = liftQ (p x) := by
  have e : ∑ j, x j • Pi.single j (1:ℚ) = x := by
    funext i
    simp [sum_apply,Pi.single_apply]
  have eq : p x = ∑ j, x j • p (Pi.single j 1) := by
    conv => lhs; rw [← e]
    simp only [map_sum,map_smul]
  rw [expand,eq]
  funext i
  simp [liftQ,sum_apply]

theorem geometry {S : Set (J → ℝ)}
    (rat : ∀ y ∈ S, ∃ x : J → ℚ, (fun j => (x j : ℝ)) = y) :
    ∃ P a, Geometry S P a := by
  let W := space S
  obtain ⟨g,hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let p := W.subtype.comp g
  have fix : ∀ x ∈ W, p x = x := by
    intro x h
    have e : g (W.subtype ⟨x,h⟩) = ⟨x,h⟩ := LinearMap.congr_fun hg ⟨x,h⟩
    exact congrArg W.subtype e
  have col : ∀ j : J, p (Pi.single j 1) ∈ space S := fun j => (g (Pi.single j 1)).property
  choose a b using fun j => segment (col j)
  refine ⟨mat p,∑ j, a j,?_,1,zero_lt_one,?_⟩
  · intro y h
    obtain ⟨x,e⟩ := rat y h
    change liftQ x = y at e
    rw [← e,cast_proj,fix x (Submodule.subset_span (show liftQ x ∈ S by rwa [e]))]
  · intro z hz small
    have f : proj (mat p) z = z := by
      obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hz
      rw [expand p y,map_sum]
      apply sum_congr rfl
      intro j _
      rw [map_smul,cast_proj,fix _ (col j)]
    have eq : liftQ (∑ j, a j) + z =
        ∑ j, (liftQ (a j) + z j • liftQ (p (Pi.single j 1))) := by
      rw [sum_add_distrib,← expand p z,f]
      congr 1
      funext i
      simp [liftQ,sum_apply]
    rw [show (fun j => ((∑ j, a j) j:ℝ)) = liftQ (∑ j, a j) from rfl,eq]
    exact hullSum _ (fun j => b j (z j) (small j)) _
end Amplify.U.Select
