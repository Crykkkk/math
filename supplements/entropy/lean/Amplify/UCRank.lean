import Amplify.UCRankCheck
import Amplify.UTRealize

/-!
Every fixed rational affine image of the integer rank vectors over ℚ
or any fixed finite field is a computably enumerable set of rational points.
-/
noncomputable section
namespace Amplify.U
open Classical Finset

namespace RankCE
variable {A K k : Type} [Primcodable A] [Inhabited A] [Fintype K] [Field k]
    (C : RingCode A k)

theorem raw_dim (h : Finset K → ℕ) :
    (fun s => (h s:ℝ)) ∈ rankRaw K k ↔ ∃ p : Data K A, Ok C p ∧ dim p = h := by
  rw [Restrict.raw_iff]
  constructor
  · rintro ⟨d,n,c,hc,e⟩
    refine ⟨save C c,ok_save C c hc,?_⟩
    rw [dim_save]
    funext s
    exact Nat.cast_injective (R:=ℝ) (congrFun e.symm s)
  · rintro ⟨p,hp,rfl⟩
    exact ⟨dim p,p.1,_,ok_make C p hp,rfl⟩

include C

theorem rank_affine {d : ℕ} (M : Fin d → Finset K → ℚ) (a : Fin d → ℚ) :
    Select.RationalCE ((fun h i => a i + ∑ s, M i s * (h s:ℚ)) ''
      {h : Finset K → ℕ | (fun s => (h s:ℝ)) ∈ rankRaw K k}) := by
  have e : {h : Finset K → ℕ | (fun s => (h s:ℝ)) ∈ rankRaw K k} =
      dim '' {p : Data K A | Ok C p} := by
    ext h
    exact raw_dim C h
  rw [e,Set.image_image]
  exact Select.rationalCE_affine (ok_pr C K) dim_pr M a

theorem rank_linear {d : ℕ} (m : Fin d → Form K) :
    Select.RationalCE ((fun h i => ∑ s, (m i s:ℚ) * (h s:ℚ)) ''
      {h : Finset K → ℕ | (fun s => (h s:ℝ)) ∈ rankRaw K k}) := by
  simpa using rank_affine C (fun i s => (m i s:ℚ)) (fun _ => 0)

end RankCE

namespace Select
variable {K : Type} [Fintype K] {d : ℕ}

theorem rationalCE_rank_rat (m : Fin d → Form K) :
    RationalCE ((fun h i => ∑ s, (m i s:ℚ) * (h s:ℚ)) ''
      {h : Finset K → ℕ | (fun s => (h s:ℝ)) ∈ rankRaw K ℚ}) :=
  RankCE.rank_linear RankCE.rationalCode m

theorem rationalCE_rank_finite (k : Type) [Field k] [Fintype k] (m : Fin d → Form K) :
    RationalCE ((fun h i => ∑ s, (m i s:ℚ) * (h s:ℚ)) ''
      {h : Finset K → ℕ | (fun s => (h s:ℝ)) ∈ rankRaw K k}) := by
  letI : Inhabited k := ⟨0⟩
  letI : Primcodable k := Primcodable.ofEquiv _ (Fintype.equivFin k)
  exact RankCE.rank_linear (RankCE.finiteCode k) m

theorem rationalCE_rank_zmod (p : ℕ) [Fact p.Prime] (m : Fin d → Form K) :
    RationalCE ((fun h i => ∑ s, (m i s:ℚ) * (h s:ℚ)) ''
      {h : Finset K → ℕ | (fun s => (h s:ℝ)) ∈ rankRaw K (ZMod p)}) :=
  rationalCE_rank_finite (ZMod p) m

end Select
end Amplify.U
