import Amplify.UTrace

/-! Tree arithmetic interface of Lemma 3. The input word is in reading order.
A push extends it at the right. None is mass and some j is coordinate j. -/
noncomputable section
namespace Amplify.U
open Finset

inductive Hull {E : Type} [Zero E] [Add E] [SMul ℝ E] (S : Set E) : E → Prop
  | zero : Hull S 0
  | basic {x} : x ∈ S → Hull S x
  | add {x y} : Hull S x → Hull S y → Hull S (x+y)
  | scale (c : ℝ) {x} : 0 ≤ c → Hull S x → Hull S (c • x)

namespace Tree
variable {B J : Type} (bit : B → J → Bool)
def xi : List B → J → ℝ
  | [], _ => 0
  | b::w, j => (xi w j + if bit b j then 1 else 0)/2

def ray (w : List B) : Option J → ℝ
  | none => 1
  | some j => xi bit w j

def generators (D : List B → Prop) : Set (Option J → ℝ) :=
  {x | ∃ w, D w ∧ x = ray bit w}

variable [Fintype B]
def q (B : Type) [Fintype B] := 2 * Fintype.card B

structure Integral (v : List B) where
  W : List B → Option J → ℕ
  input : List B → ℕ
  finite : {w | ∃ i, W w i ≠ 0}.Finite
  support : ∀ w, w ≠ v → input w = 0
  pos : 0 < input v
  mass : ∀ w, q B * W w none = input w + ∑ b, W (w ++ [b]) none
  digit : ∀ w j, 2 * q B * W w (some j) =
    ∑ b, (W (w ++ [b]) (some j) + if bit b j then W (w ++ [b]) none else 0)
  root : ∀ i, (W [] i:ℝ) = 2^v.length * ray bit v i

structure Approx (D : List B → Prop) (A : ℕ) (δ F : ℝ) (x : Option J → ℝ)
    (m t : ℕ) where
  W : List B → Option J → ℝ
  input : List B → ℝ
  bounds : ∀ w, w.length ≤ m → ∀ i, 0 ≤ W w i ∧ W w i ≤ F
  inp : ∀ w, w.length < m → 0 ≤ input w ∧ input w ≤ F
  bad : ∀ w, w.length < m → ¬D w →
    input w ≤ (1/2:ℝ)^t * F + (w.length + 4 : ℝ) * (4096 * δ)
  mass : ∀ w, w.length < m →
    |(q B:ℝ) * W w none - (input w + ∑ b, W (w ++ [b]) none)| ≤
      (A:ℝ) * (w.length + 2 : ℝ) * (4096 * δ)
  digit : ∀ w, w.length < m → ∀ j,
    |2 * (q B:ℝ) * W w (some j) -
      ∑ b, (W (w ++ [b]) (some j) + if bit b j then W (w ++ [b]) none else 0)| ≤
        (A:ℝ) * (w.length + 2 : ℝ) * (4096 * δ)
  root : W [] = x

def factor (A : ℕ) : ℕ := 4096 * (6*A+10)
def Near (D : List B → Prop) (A : ℕ) (δ : ℝ) (x : Option J → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y, Hull (generators bit D) y ∧
    ∀ i, |x i - y i| ≤ (factor A:ℝ)*δ + ε

end Tree
end Amplify.U
