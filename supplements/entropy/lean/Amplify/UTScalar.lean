import Amplify.UTRealize

/-! Restriction of scalars multiplies all the ranks by one common
extension degree. No choice of bases is required in this step. -/
noncomputable section
namespace Amplify.U.Restrict
open Classical Finset Module
variable {K L V : Type} [Field L] [AddCommGroup V] [Module L V]
variable (F : Type) [Field F] [Algebra F L] [Module F V] [IsScalarTower F L V]

theorem restrict_sup (p q : Submodule L V) :
    (p ⊔ q).restrictScalars F = p.restrictScalars F ⊔ q.restrictScalars F := by
  ext x
  change x ∈ p ⊔ q ↔ _
  rw [Submodule.mem_sup,Submodule.mem_sup]
  rfl

theorem restrict_sum (v : K → Submodule L V) (s : Finset K) :
    (s.sup v).restrictScalars F = s.sup (fun i => (v i).restrictScalars F) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => rw [sup_insert,sup_insert,restrict_sup,ih]

theorem restrict_rank (p : Submodule L V) :
    finrank F (p.restrictScalars F) = finrank F L * finrank L p := by
  rw [← finrank_mul_finrank F L ↥(p.restrictScalars F)]
  rw [(Submodule.restrictScalarsEquiv F L V p).finrank_eq]

theorem restrict_profile (v : K → Submodule L V) :
    profile Rank.H (fun i => (v i).restrictScalars F) =
      (finrank F L:ℝ) • profile Rank.H v := by
  funext s
  rw [profile,← restrict_sum,Pi.smul_apply,smul_eq_mul,profile,Rank.H,Rank.H,restrict_rank,Nat.cast_mul]

theorem restrict_raw [FiniteDimensional F L] [FiniteDimensional L V]
    (v : K → Submodule L V) :
    (finrank F L:ℝ) • profile Rank.H v ∈ rankRaw K F := by
  letI := FiniteDimensional.trans F L V
  exact ⟨V,inferInstance,inferInstance,inferInstance,_,(restrict_profile F v).symm⟩

end Amplify.U.Restrict
