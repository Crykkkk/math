import Amplify.UTMakeCert
import Amplify.UTReadCert

/-! Rank profiles are exactly the dimension data in finite certificates. -/
noncomputable section
namespace Amplify.U.Restrict
open Classical Module

theorem raw_iff {K k : Type} [Field k] (h : Profile K) :
    h ∈ rankRaw K k ↔ ∃ (d : Finset K → ℕ) (n : ℕ) (u : Cert K d n k),
      u.Valid ∧ h = fun s => (d s:ℝ) := by
  constructor
  · rintro ⟨V,_,_,_,v,rfl⟩
    obtain ⟨c,hc⟩ := make v
    exact ⟨_,_,c,hc,rfl⟩
  · rintro ⟨_,_,c,hc,rfl⟩
    exact hc.raw

end Amplify.U.Restrict
