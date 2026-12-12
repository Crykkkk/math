import Amplify.IndexGroup

/-! Integer thresholds without a divisibility assumption. A balanced
form with k+1 positive summands gains k empty groups for every original
group. Empty groups add no entropy charge for the original coordinates. -/
noncomputable section
namespace Amplify.Index
open Classical Finset
variable {I N : Type} [Fintype I] [Fintype N] {k : ℕ}

abbrev Groups (k : ℕ) (N : Type) :=
  (Fin (k+1) ⊕ N) ⊕ ((Fin (k+1) ⊕ N) × Fin k)

structure Balanced (I N : Type) [Fintype N] (k : ℕ) where
  P : Fin (k+1) → Finset I
  M : N → Finset I
  match_count : ∀ i, (∑ p, if i ∈ P p then 1 else 0 : ℕ) =
    ∑ j, if i ∈ M j then 1 else 0

namespace Balanced
variable (b : Balanced I N k)
def demand : Costs I (Groups k N) k where
  given
    | .inl (.inl p) => b.P p
    | _ => ∅
  want
    | .inl (.inl p) => (b.P p)ᶜ
    | .inl (.inr j) => b.M j
    | .inr _ => ∅
  sep := by
    rintro ((p|j)|d) i <;> simp
  bal := by
    intro i
    rw [Finset.card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
    have e : (∑ p, if i ∈ (b.P p)ᶜ then 1 else 0 : ℕ) +
        (∑ j, if i ∈ b.M j then 1 else 0 : ℕ) = k+1 := by
      rw [← b.match_count,← sum_add_distrib]
      have h (p) : (if i ∈ (b.P p)ᶜ then 1 else 0 : ℕ) +
          (if i ∈ b.P p then 1 else 0) = 1 := by by_cases a : i ∈ b.P p <;> simp [a]
      simp only [h]
      simp
    simpa using e

def score {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : I → Obs Ω) :=
  (∑ p, μ.H ((b.P p).sup v)) - ∑ j, μ.H ((b.M j).sup v)

theorem score_eq {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : I → Obs Ω) :
    b.demand.val μ.H v = b.score μ v := by
  have h (p) : condH μ.H (((b.P p)ᶜ).sup v) ((b.P p).sup v) =
      μ.H (univ.sup v) - μ.H ((b.P p).sup v) := by
    have u : (b.P p)ᶜ ∪ b.P p = univ := by ext i; by_cases a : i ∈ b.P p <;> simp [a]
    rw [condH,← Finset.sup_union,u]
  rw [Costs.val,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [demand,h]
  simp only [score,Finset.sup_empty,condH,sup_bot_eq,μ.shannon.empty,
    sub_zero,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

def r (k : ℕ) (N : Type) [Fintype N] := (k+1+Fintype.card N)*(k+2)

theorem arith (k : ℕ) (N : Type) [Fintype N] :
    r k N * (k+1) = Fintype.card (Groups k N) * (k+2) := by
  simp only [r,Groups,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

def threshold (I N : Type) [Fintype I] [Fintype N] (k : ℕ) :=
  r k N + k * Fintype.card (Original I (Groups k N) k)

theorem converse (h : Saves b.demand.net (threshold I N k)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (v : I → Obs Ω), 0 < b.score μ v := by
  obtain ⟨Ω,fin,μ,v,e⟩ := b.demand.saving_violation (arith k N) h
  exact ⟨Ω,fin,μ,v,(b.score_eq μ v) ▸ e⟩

theorem achieve {Ω : Type} [Fintype Ω] [AddCommGroup Ω] (v : I → Obs Ω)
    (stable : ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y)
    (h : 0 < b.score (Law.uniform Ω) v) : Saves b.demand.net (threshold I N k) := by
  apply b.demand.group_saving v stable (arith k N)
  rwa [score_eq]

end Balanced
end Amplify.Index
