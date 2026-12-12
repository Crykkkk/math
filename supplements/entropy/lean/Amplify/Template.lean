import Amplify.Machine
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Option

/-! The two-site template. Each variable label is a parity and either a site
coordinate or a directed edge coordinate. -/
noncomputable section
namespace Amplify
open Classical

inductive SiteKey (Q A : Type) where
  | frame (c : Col)
  | state (c : Col) (q : Q)
  | digit (c : Col) (i : Bool) (a : Option A)
  | aux (c : Col) (i : Bool)
  | w (r : Guard Q A) (c : Col)
  | p (r : Guard Q A) (c : Col) (i : Bool)
  deriving Fintype

inductive EdgeKey (Q A : Type) where
  | d (c : Col) (i : Bool)
  | t (r : Guard Q A) (c : Col)
  deriving Fintype

abbrev Label (Q A : Type) := Bool × (SiteKey Q A ⊕ EdgeKey Q A)
abbrev Template (Q A L : Type) := Label Q A → L
abbrev Site (Q A L : Type) := SiteKey Q A → L
abbrev Edge (Q A L : Type) := EdgeKey Q A → L

variable {Q A L : Type}
def site (v : Template Q A L) (z : Bool) : Site Q A L := fun k => v (z,.inl k)
def edge (v : Template Q A L) (z : Bool) : Edge Q A L := fun k => v (z,.inr k)

variable [SemilatticeSup L] [OrderBot L]

def packet [Fintype Q] [Fintype A] (u : Site Q A L) : L := Finset.univ.sup u
def frames (u : Site Q A L) : L := u (.frame 0) ⊔ u (.frame 1) ⊔ u (.frame 2)
def pairAt (c : Col) (f : Col → L) : L := f (first c) ⊔ f (second c)
def src (u : Site Q A L) (c : Col) : L := pairAt c fun j => u (.frame j)
def test (u : Site Q A L) (r : Guard Q A) (j : Col) : L :=
  u (.state j r.1) ⊔ u (.digit j false (r.2 false)) ⊔ u (.digit j true (r.2 true))
def guardPair (u : Site Q A L) (r : Guard Q A) (c : Col) : L :=
  pairAt c (test u r)
def pairD (e : Edge Q A L) (c : Col) (i : Bool) : L := pairAt c fun j => e (.d j i)
def pairL (u : Site Q A L) (c : Col) (i : Bool) : L := pairAt c fun j => u (.aux j i)
def pairR (u : Site Q A L) (c : Col) (i : Bool) (a : Option A) : L :=
  pairAt c fun j => u (.digit j i a)
def seed (M : Machine Q A) (v : Template Q A L) (h : L → ℝ) : ℝ :=
  ∑ c : Col, condH h (site v false (.frame c))
    (test (site v false) M.start.guard c)

end Amplify
