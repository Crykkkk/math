import Amplify.Score
import Mathlib.Computability.Primrec

/-! A finite input to the information-inequality and query compilers.
Names may repeat. Each term list is interpreted as a set. -/
namespace Amplify

abbrev EncodedInequality := List ℕ × List (List ℕ) × List (List ℕ)

namespace EncodedInequality

structure WellFormed (F : EncodedInequality) : Prop where
  names_nonempty : F.1 ≠ []
  pos : ∀ s ∈ F.2.1, s ≠ [] ∧ ∀ i ∈ s, i ∈ F.1
  neg : ∀ s ∈ F.2.2, s ≠ [] ∧ ∀ i ∈ s, i ∈ F.1

def Valid (F : EncodedInequality) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : ℕ → Obs Ω),
    0 ≤ score μ v (F.2.1.map List.toFinset) (F.2.2.map List.toFinset)

def BadUniform (F : EncodedInequality) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : AddCommGroup Ω) (v : ℕ → Obs Ω),
    score (Law.uniform Ω) v (F.2.1.map List.toFinset) (F.2.2.map List.toFinset) < 0 ∧
    ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y

end EncodedInequality
end Amplify
