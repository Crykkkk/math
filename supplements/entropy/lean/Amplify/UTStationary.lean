import Amplify.UTMove

/-! The stationary case. A separate readout is kept for every source and
destination slot. The first edge is reconstructed from the stationary root
test. All later edges use the shared incoming-edge auxiliaries. -/
noncomputable section
namespace Amplify.UT
open Finset
open Fixed.Rect (Reads Delivery Stack)
variable {L : Type} [SemilatticeSup L] [OrderBot L] {H : L → ℝ} {δ : ℝ}
    {m n k l : ℕ}

/-- Recovery hypotheses for one placement with arbitrary controls. -/
structure Rest (L : Type) (k l : ℕ) where
  n : ℕ
  old : Fin k → Stack L
  next : Fin l → Stack L
  state : Fin l → L
  guard : L
  T : Fin l → L
  P : Fin l → ℕ → L

namespace Rest
variable (a : Rest L k l)

def aux := univ.sup fun i => (a.old i).extra a.n
def target (j : Fin l) := a.state j ⊔ (a.next j).evidence a.n
def dig (d : ℕ) := univ.sup fun i => (a.old i).digit d
def inc (d : ℕ) := univ.sup fun i => (a.old i).incoming d
def edge (d : ℕ) := univ.sup fun i => (a.old i).edge d
def known (w : L) := (⊥ : L) ⊔ (a.aux ⊔ w)

structure Local (H : L → ℝ) (δ : ℝ) (m : ℕ) (w : L) : Prop where
  length : a.n+1 ≤ m
  old : ∀ i, (a.old i).evidence a.n ≤ w
  guard : a.guard ≤ w
  t : ∀ j, a.T j ≤ w
  mask : ∀ j d, d < a.n → a.P j (d+1) ≤ w
  bridge : ∀ i d, d < a.n → condH H ((a.old i).incoming (d+1)) ((a.old i).edge d) ≤ δ
  state : ∀ j, condH H (a.state j) (a.guard ⊔ a.T j) ≤ δ
  top : ∀ j, condH H ((a.next j).digit 0) (a.guard ⊔ a.T j) ≤ δ
  first : 0 < a.n → ∀ j, condH H ((a.next j).edge 0)
    (a.guard ⊔ a.T j ⊔ a.P j 1 ⊔ a.edge 0) ≤ δ
  tail_digit : ∀ j d, d < a.n →
    condH H ((a.next j).digit (d+1)) (a.P j (d+1) ⊔ a.inc (d+1) ⊔ a.dig (d+1)) ≤ δ
  tail_edge : ∀ j d, d+1 < a.n →
    condH H ((a.next j).edge (d+1))
      (a.P j (d+1) ⊔ a.P j (d+2) ⊔ a.inc (d+1) ⊔ a.edge (d+1)) ≤ δ

variable {a} {w : L}

theorem base_le : w ≤ a.known w := le_sup_right.trans le_sup_right

theorem incoming {d : ℕ} (hd : d < a.n) : a.inc (d+1) ≤ a.known w := by
  refine Finset.sup_le ?_
  intro i hi
  have e : (a.old i).extra a.n ≤ a.aux :=
    le_sup (f:=fun b => (a.old b).extra a.n) hi
  exact ((a.old i).incoming_le hd).trans (e.trans (le_sup_left.trans le_sup_right))

namespace Local
variable (r : a.Local H δ m w)
include r

theorem dig_known {d : ℕ} (hd : d ≤ a.n) : a.dig d ≤ w :=
  Finset.sup_le fun i _ => ((a.old i).digit_le hd).trans (r.old i)

theorem edge_known {d : ℕ} (hd : d < a.n) : a.edge d ≤ w :=
  Finset.sup_le fun i _ => ((a.old i).edge_le hd).trans (r.old i)

theorem read_stack (j : Fin l) :
    Reads H δ (2*a.n+1) ((a.next j).evidence a.n) (a.known w) := by
  apply Stack.reads
  · intro d hd
    cases d with
    | zero => exact Reads.one ((sup_le r.guard (r.t j)).trans base_le) (r.top j)
    | succ d =>
      exact Reads.one (sup_le (sup_le ((r.mask j d hd).trans base_le) (incoming hd))
        ((r.dig_known hd).trans base_le)) (r.tail_digit j d hd)
  · intro d hd
    cases d with
    | zero =>
      exact Reads.one ((sup_le (sup_le (sup_le r.guard (r.t j)) (r.mask j 0 hd))
        (r.edge_known hd)).trans base_le) (r.first hd j)
    | succ d =>
      have hd' := Nat.lt_trans (Nat.lt_succ_self d) hd
      exact Reads.one (sup_le (sup_le
        ((sup_le (r.mask j d hd') (r.mask j (d+1) hd)).trans base_le) (incoming hd'))
        ((r.edge_known hd).trans base_le)) (r.tail_edge j d hd)

theorem deliver : Delivery H δ m k w a.target := by
  refine ⟨a.aux,⊥,?_,Reads.none rfl,?_⟩
  · exact Reads.columns fun i => ((a.old i).extras (r.old i) (r.bridge i)).weaken
      ((Nat.le_succ _).trans r.length)
  · intro j
    have hs := Reads.one ((sup_le r.guard (r.t j)).trans (base_le (a:=a))) (r.state j)
    have hl := r.length
    exact (hs.joined (r.read_stack j)).weaken (by omega)

end Local
end Rest
end Amplify.UT
