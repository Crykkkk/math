import Amplify.CompilerInterface
import Amplify.CompilerBase
import Amplify.ModelInterface
import Amplify.Template

/-! Natural-number syntax used by the effective entropy compiler.
Each row is a conditional entropy, a mutual information, or a three-frame
total correlation. A coordinate is encoded by a tagged tuple of integers. -/
namespace Amplify.Raw

abbrev Row := Bool × Bool × List ℕ × List ℕ × List ℕ
abbrev Rows := List Row

def fd (x y : List ℕ) : Row := (false,false,x,y,[])
def mutualInfo (x y : List ℕ) : Row := (false,true,x,y,[])
def triple (x y z : List ℕ) : Row := (true,false,x,y,z)

def readRow (t : Row) : Compiler.Test ℕ :=
  let x := t.2.2.1.toFinset
  let y := t.2.2.2.1.toFinset
  let z := t.2.2.2.2.toFinset
  if t.1 then .triple x y z else if t.2.1 then .indep x y else .fd x y

abbrev RGuard := ℕ × Option ℕ × Option ℕ
abbrev RAct := ℕ × Bool × ℕ

def key (z : Bool) (j : Col) (t : ℕ) (i : Bool) (r : RGuard) : ℕ :=
  Encodable.encode (z,j,t,i,r)

def frame (z : Bool) (j : Col) : ℕ := key z j 0 false (0, none, none)
def state (z : Bool) (j : Col) (q : ℕ) : ℕ := key z j 1 false (q, none, none)
def digit (z : Bool) (j : Col) (i : Bool) (a : Option ℕ) : ℕ := key z j 2 i (0, a, none)
def aux (z : Bool) (j : Col) (i : Bool) : ℕ := key z j 3 i (0, none, none)
def w (z : Bool) (r : RGuard) (j : Col) : ℕ := key z j 4 false r
def mask (z : Bool) (r : RGuard) (j : Col) (i : Bool) : ℕ := key z j 5 i r
def bridge (z : Bool) (j : Col) (i : Bool) : ℕ := key z j 6 i (0, none, none)
def central (z : Bool) (r : RGuard) (j : Col) : ℕ := key z j 7 false r

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

def encodeGuard (r : Guard (Q x) A) : RGuard :=
  (p.encodeQ x r.1, (r.2 false).map p.encodeA, (r.2 true).map p.encodeA)

def encodeAct (a : Act (Q x) A) : RAct := (p.encodeQ x a.q, a.s, p.encodeA a.b)

def encodeLabel : Label (Q x) A → ℕ
  | (z,.inl (.frame j)) => frame z j
  | (z,.inl (.state j q)) => state z j (p.encodeQ x q)
  | (z,.inl (.digit j i a)) => digit z j i (a.map p.encodeA)
  | (z,.inl (.aux j i)) => aux z j i
  | (z,.inl (.w r j)) => w z (encodeGuard p x r) j
  | (z,.inl (.p r j i)) => mask z (encodeGuard p x r) j i
  | (z,.inr (.d j i)) => bridge z j i
  | (z,.inr (.t r j)) => central z (encodeGuard p x r) j

end Amplify.Raw
