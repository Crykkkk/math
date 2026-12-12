import Amplify.UDomains

/-! Finite certificates for the simultaneous ranks of all subfamilies.
Each sum space has a coordinate basis and a left inverse. Both inclusions
relating the sum to the singleton spaces are witnessed explicitly. -/
noncomputable section
namespace Amplify.U.Restrict
open Classical Finset

structure Cert (K : Type) (d : Finset K → ℕ) (n : ℕ) (k : Type) where
  u (s : Finset K) : Fin (d s) → Fin n → k
  w (s : Finset K) : Fin n → Fin (d s) → k
  a (s : Finset K) (i : K) : Fin (d {i}) → Fin (d s) → k
  b (s : Finset K) (i : K) : Fin (d s) → Fin (d {i}) → k

namespace Cert
variable {K k : Type} {d : Finset K → ℕ} {n : ℕ}

def Valid [CommRing k] (c : Cert K d n k) : Prop :=
  (∀ s j l, (∑ z, c.u s j z * c.w s z l) = if j = l then 1 else 0) ∧
  (∀ s i, i ∈ s → ∀ j z, c.u {i} j z = ∑ l, c.a s i j l * c.u s l z) ∧
  (∀ s j z, c.u s j z = ∑ i ∈ s, ∑ l, c.b s i j l * c.u {i} l z)

end Cert
end Amplify.U.Restrict
