import Amplify.UTCert

/-! Reading the rank of every subset directly from a certificate. -/
noncomputable section
namespace Amplify.U.Restrict.Cert
open Classical Finset Module
variable {K k : Type} {d : Finset K → ℕ} {n : ℕ} [Field k] {c : Cert K d n k}

def subspace (c : Cert K d n k) (s : Finset K) :=
  Submodule.span k (Set.range (c.u s))

def model (c : Cert K d n k) (i : K) := c.subspace {i}

namespace Valid
variable (h : c.Valid)
include h

theorem independent (s : Finset K) : LinearIndependent k (c.u s) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g e l
  have p : ∑ z, (∑ j, g j • c.u s j) z * c.w s z l = 0 := by rw [e]; simp
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc] at p
  rw [sum_comm] at p
  simpa only [← mul_sum,h.1 s,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq'] using p

theorem space (s : Finset K) : s.sup c.model = c.subspace s := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have eq : c.u {i} j = ∑ l, c.a s i j l • c.u s l := by
      funext z
      simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using h.2.1 s i hi j z
    rw [eq]
    exact (c.subspace s).sum_mem fun l _ =>
      (c.subspace s).smul_mem _ (Submodule.subset_span ⟨l,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have eq : c.u s j = ∑ i ∈ s, ∑ l, c.b s i j l • c.u {i} l := by
      funext z
      simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using h.2.2 s j z
    rw [eq]
    refine (s.sup c.model).sum_mem fun i hi => ?_
    apply (show c.model i ≤ s.sup c.model from le_sup hi)
    exact (c.model i).sum_mem fun l _ =>
      (c.model i).smul_mem _ (Submodule.subset_span ⟨l,rfl⟩)

theorem profile_eq : profile Rank.H c.model = (fun s => (d s:ℝ)) := by
  funext s
  rw [profile,h.space,Rank.H,subspace,finrank_span_eq_card (h.independent s),Fintype.card_fin]

theorem raw : (fun s => (d s:ℝ)) ∈ rankRaw K k :=
  ⟨Fin n → k,inferInstance,inferInstance,inferInstance,c.model,h.profile_eq.symm⟩

end Valid
end Amplify.U.Restrict.Cert
