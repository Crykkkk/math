import Amplify.UTPushCert
import Mathlib.RingTheory.Jacobson.Ring

/-! Specialize all entries simultaneously to a finite extension of the
base field. The basis and inclusion equations survive every residue map. -/
noncomputable section
namespace Amplify.U.Restrict
open Classical Module
variable {K k : Type} [Fintype K] [Field k]

theorem Cert.Valid.residue {d : Finset K → ℕ} {n : ℕ} {c : Cert K d n k}
    (h : c.Valid) (F : Type) [Field F] [Algebra F k] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L)
      (b : Cert K d n L), b.Valid := by
  obtain ⟨R,ht,b,hb⟩ := h.finite_type F
  obtain ⟨M,hm⟩ := Ideal.exists_maximal R
  letI := Ideal.Quotient.field M
  letI := finite_of_finite_type_of_isJacobsonRing F (R ⧸ M)
  exact ⟨R ⧸ M,inferInstance,inferInstance,inferInstance,_,hb.map (Ideal.Quotient.mk M)⟩

theorem residue (F : Type) [Field F] [Algebra F k] {h : Profile K} (p : h ∈ rankRaw K k) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L), h ∈ rankRaw K L := by
  obtain ⟨_,_,_,q,rfl⟩ := (raw_iff h).mp p
  obtain ⟨L,f,a,dim,b,hb⟩ := q.residue F
  exact ⟨L,f,a,dim,hb.raw⟩

omit [Fintype K] in
theorem extend (k : Type) [Field k] {F : Type} [Field F] [Algebra F k]
    {h : Profile K} (p : h ∈ rankRaw K F) : h ∈ rankRaw K k := by
  obtain ⟨_,_,_,q,rfl⟩ := (raw_iff h).mp p
  exact (q.map (algebraMap F k)).raw

end Amplify.U.Restrict
