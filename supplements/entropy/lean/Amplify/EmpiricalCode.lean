import Amplify.CompilerInterface

/-! A finitely checkable certificate for a strict entropy violation.
The first natural gives the number of rows. Missing entries are zero. -/
namespace Amplify.Empirical

abbrev TapeData := ℕ × List ℕ × List (List ℕ)

def weight (t : TapeData) (i : ℕ) := t.2.1.getD i 0
def symbol (t : TapeData) (i x : ℕ) := (t.2.2.getD x []).getD i 0
def value (t : TapeData) (s : List ℕ) (x : ℕ) :=
  s.map fun i => symbol t i x
def denom (t : TapeData) := ((List.range t.1).map (weight t)).sum
def freq (t : TapeData) (s : List ℕ) (x : ℕ) :=
  ((List.range t.1).map fun y => if value t s x = value t s y then weight t y else 0).sum
def prodOne (t : TapeData) (s : List ℕ) :=
  ((List.range t.1).map fun x => freq t s x ^ weight t x).prod
def lower (t : TapeData) (p : List (List ℕ)) := (p.map (prodOne t)).prod
def upper (t : TapeData) (p : List (List ℕ)) := denom t ^ (denom t * p.length)
def check (F : EncodedInequality) (t : TapeData) : Bool :=
  decide (0 < denom t) &&
    decide (upper t F.2.1 * lower t F.2.2 < upper t F.2.2 * lower t F.2.1)

end Amplify.Empirical
