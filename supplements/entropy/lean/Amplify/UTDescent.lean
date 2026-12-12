import Amplify.UTResidue
import Amplify.UTScalar

/-! Descent of rank profiles from any field extension. A single positive
integer works simultaneously for every subset. Consequently even the
finite conic hulls, before topological closure, agree. -/
noncomputable section
namespace Amplify.U.Restrict
open Classical Module

theorem positive_multiple {K k : Type} [Fintype K] [Field k]
    (F : Type) [Field F] [Algebra F k] {h : Profile K} (p : h ∈ rankRaw K k) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) • h ∈ rankRaw K F := by
  obtain ⟨L,_,_,_,V,_,_,_,v,rfl⟩ := residue F p
  letI := Module.compHom V (algebraMap F L)
  letI := IsScalarTower.of_compHom F L V
  exact ⟨finrank F L,finrank_pos,restrict_raw F v⟩

theorem rankHull_eq (K F k : Type) [Fintype K] [Field F] [Field k] [Algebra F k] :
    Hull (rankRaw K k) = Hull (rankRaw K F) := by
  funext h
  apply propext
  constructor
  · intro a
    induction a with
    | zero => exact .zero
    | basic m =>
      obtain ⟨n,pos,b⟩ := positive_multiple F m
      have hp : 0 < (n:ℝ) := by exact_mod_cast pos
      have q := Hull.scale _ (inv_pos.mpr hp).le (Hull.basic b)
      rwa [inv_smul_smul₀ hp.ne'] at q
    | add _ _ p q => exact .add p q
    | scale c hc _ p => exact .scale c hc p
  · intro a
    induction a with
    | zero => exact .zero
    | basic m => exact .basic (extend k m)
    | add _ _ p q => exact .add p q
    | scale c hc _ p => exact .scale c hc p

theorem rankCone_eq (K F k : Type) [Fintype K] [Field F] [Field k] [Algebra F k] :
    rankCone K k = rankCone K F := by
  unfold rankCone closedCone
  rw [rankHull_eq K F k]

theorem rankCone_Q (K k : Type) [Fintype K] [Field k] [CharZero k] :
    rankCone K k = rankCone K ℚ :=
  rankCone_eq K ℚ k

theorem rankCone_ZMod (K k : Type) [Fintype K] [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : rankCone K k = rankCone K (ZMod p) := by
  letI : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  exact rankCone_eq K (ZMod p) k

theorem rankCone_same_char (K k L : Type) [Fintype K] [Field k] [Field L]
    (p : ℕ) [CharP k p] [CharP L p] : rankCone K k = rankCone K L := by
  rcases CharP.char_is_prime_or_zero k p with hp|rfl
  · letI : Fact p.Prime := ⟨hp⟩
    exact (rankCone_ZMod K k p).trans (rankCone_ZMod K L p).symm
  · letI := CharP.charP_to_charZero k
    letI := CharP.charP_to_charZero L
    exact (rankCone_Q K k).trans (rankCone_Q K L).symm

end Amplify.U.Restrict
