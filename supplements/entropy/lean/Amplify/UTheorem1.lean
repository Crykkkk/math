import Amplify.UNClosed
import Amplify.UTDescent
import Amplify.UCRank

/-! Necessity over every field, and the complete equivalence.
Specialization uses a finite extension of the prime field and a uniform
positive multiplicity. No computability of the original field is assumed. -/
noncomputable section
namespace Amplify.U
open Classical Select CommonBit Finset
variable {K : Type} [Fintype K] {d : ℕ}

namespace RankCE

def listed (k : Type) [Field k] (m : Fin d → Form K) :=
  (fun h i => ∑ s, (m i s:ℚ) * (h s:ℚ)) ''
    {h : Finset K → ℕ | (fun s => (h s:ℝ)) ∈ rankRaw K k}

theorem equal_image (k : Type) [Field k] (m : Fin d → Form K) :
    imageAt m '' rankRaw K k = realify '' listed k m := by
  have e (h : Finset K → ℕ) :
      realify (fun i => ∑ s, (m i s:ℚ) * (h s:ℚ)) =
        imageAt m (fun s => (h s:ℝ)) := by
    funext i
    simp [realify,imageAt,eval,Rat.cast_sum]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,_,_,_,rfl⟩ := (Restrict.raw_iff _).mp hx
    exact ⟨_,⟨h,hx,rfl⟩,e h⟩
  · rintro ⟨_,⟨h,hx,rfl⟩,rfl⟩
    exact ⟨_,hx,(e h).symm⟩

theorem generated (k : Type) [Field k] (m : Fin d → Form K) (ce : RationalCE (listed k m)) :
    Generated (closure (imageAt m '' rankCone K k)) := by
  have b : rankRaw K k ⊆ rankCone K k := fun _ h => closedCone.basic h
  refine ⟨_,ce,?_⟩
  rw [rank_generators b b m,equal_image]

end RankCE

theorem rank_necessity (k : Type) [Field k] (m : Fin d → Form K) :
    Generated (closure (imageAt m '' rankCone K k)) := by
  obtain ⟨p,h⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp|rfl
  · letI : Fact p.Prime := ⟨hp⟩
    rw [Restrict.rankCone_ZMod K k p]
    exact RankCE.generated _ _ (rationalCE_rank_zmod p m)
  · letI := CharP.charP_to_charZero k
    rw [Restrict.rankCone_Q K k]
    exact RankCE.generated _ _ (rationalCE_rank_rat m)

theorem RankImage.generated {k : Type} [Field k] {C : Set (Fin d → ℝ)}
    (h : RankImage k C) : Generated C := by
  obtain ⟨n,L,rfl⟩ := h
  rw [rational_image (rank _ k)]
  exact rank_necessity _ _

/-- Theorem 1. No separate closedness or convexity assumption is needed.
Each of the four predicates already implies both properties. -/
theorem theorem1 (d : ℕ) :
    ∃ n : ℕ, ∀ C : Set (Fin d → ℝ),
      (Generated C ↔ EntropyImage C) ∧
      (∀ (k : Type) [Field k], Generated C ↔ RankImage k C) ∧
      (Generated C ↔ Simultaneous n C) := by
  obtain ⟨n,h⟩ := generated_simultaneous d
  refine ⟨n,fun C => ⟨⟨fun v => (h C v).entropyImage,EntropyImage.generated⟩,
    ?_,⟨h C,fun v => v.entropyImage.generated⟩⟩⟩
  intro k f
  exact ⟨fun v => (h C v).rankImage k,RankImage.generated⟩

end Amplify.U
