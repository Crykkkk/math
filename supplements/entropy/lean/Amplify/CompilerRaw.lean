import Amplify.CompilerData

/-!
The effective compiler uses only lists and primitive recursive table lookups.
No enumeration or equality decision on abstract labels is required.
-/
namespace Amplify.Raw

abbrev Tops := List (Option ℕ)
abbrev Commands := List (RGuard × RAct)
def flags : List Bool := [false, true]
def cols : List Col := [0, 1, 2]
def tops (a : List ℕ) : Tops := none :: a.map some

def guards (qs : List ℕ) (ts : Tops) : List RGuard :=
  qs.flatMap fun q => ts.flatMap fun l => ts.map fun b => (q,l,b)

def get (r : RGuard) (i : Bool) : Option ℕ := if i then r.2.2 else r.2.1

def coords (z : Bool) (qs : List ℕ) (ts : Tops) (gs : List RGuard) : List ℕ :=
  cols.flatMap fun j =>
    frame z j ::
      (qs.map (state z j) ++
      (flags.flatMap (fun i => aux z j i :: ts.map (digit z j i)) ++
       gs.flatMap (fun r => [w z r j, mask z r j false, mask z r j true])))

def allFrames (z : Bool) : List ℕ := [frame z 0,frame z 1,frame z 2]

def source (z : Bool) (c : Col) : List ℕ :=
  [frame z (first c),frame z (second c)]

def checks (z : Bool) (r : RGuard) (j : Col) : List ℕ :=
  [state z j r.1, digit z j false r.2.1, digit z j true r.2.2]

def both (z : Bool) (r : RGuard) (c : Col) : List ℕ :=
  checks z r (first c) ++ checks z r (second c)

def bothL (z : Bool) (c : Col) (i : Bool) : List ℕ :=
  [aux z (first c) i,aux z (second c) i]

def bothR (z : Bool) (c : Col) (i : Bool) (b : Option ℕ) : List ℕ :=
  [digit z (first c) i b,digit z (second c) i b]

def bothD (z : Bool) (c : Col) (i : Bool) : List ℕ :=
  [bridge z (first c) i,bridge z (second c) i]

def singles (z : Bool) (qs : List ℕ) (ts : Tops) (gs : List RGuard) : Rows :=
  triple [frame z 0] [frame z 1] [frame z 2] ::
  fd (coords z qs ts gs) (allFrames z) ::
  (cols.flatMap (fun j => qs.map fun q => fd [state z j q] [frame z j]) ++
    (cols.flatMap (fun j => flags.flatMap fun i =>
      ts.map fun b => fd [digit z j i b] [frame z j]) ++
     cols.flatMap (fun j => flags.map fun i => fd [aux z j i] [frame z j])))

def bridges (z i : Bool) : Rows :=
  cols.map (fun j => fd [bridge z j i] ([frame z j] ++ [frame (!z) j])) ++
  cols.map (fun j => fd [aux (!z) j i] [bridge z j i])

def roots (z : Bool) (r : RGuard) (a : RAct) (c : Col) : Rows :=
  let s := a.2.1
  let joint := [central z r c] ++ [w z r c]
  let guard := both z r c
  let test := guard ++ [central z r c]
  mutualInfo joint (source z c ++ source (!z) c) ::
  fd joint (allFrames z ++ allFrames (!z)) ::
  fd (source z c) (guard ++ [frame (!z) c] ++ [central z r c]) ::
  fd [state (!z) c a.1] test ::
  fd [digit (!z) c (!s) (some a.2.2)] test ::
  fd [digit z c (!s) (get r (!s))] (guard ++ [w z r c]) ::
  fd [bridge (!z) c (!s)] joint ::
  ((if get r s = none then [fd [digit (!z) c s none] test] else []) ++
   (if get r s ≠ none then [fd [mask (!z) r c s] (test ++ bothD z c s)] else []))

def pushes (z : Bool) (r : RGuard) (a : RAct) (c : Col) : Rows :=
  let i := !a.2.1
  [fd [bridge z c i] (both z r c ++ [w z r c] ++ [mask (!z) r c i] ++ bothD z c i)]

def tails (z : Bool) (r : RGuard) (c : Col) (i : Bool) (ts : Tops) : Rows :=
  let p := [mask z r c i]
  mutualInfo p (source z c) ::
  fd p (allFrames z) ::
  (ts.map (fun b => fd [digit z c i b] (p ++ bothL z c i ++ bothR z c i b)) ++
   [fd [bridge z c i] (p ++ [mask (!z) r c i] ++ bothL z c i ++ bothD z c i)])

def rowSet (qs : List ℕ) (ts : Tops) (gs : List RGuard) (cs : Commands) : Rows :=
  mutualInfo (coords false qs ts gs) (coords true qs ts gs) ::
  (flags.flatMap (fun z => singles z qs ts gs) ++
    (flags.flatMap (fun z => flags.flatMap fun i => bridges z i) ++
     flags.flatMap (fun z => cs.flatMap fun cmd => cols.flatMap fun c =>
       roots z cmd.1 cmd.2 c ++ (pushes z cmd.1 cmd.2 c ++
         flags.flatMap (fun i => tails z cmd.1 c i ts)))))

def initial (q : ℕ) : Rows :=
  let b := fun c => fd [frame false c] (checks false (q,none,none) c)
  [b 0, b 1, b 2]

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

def commands : Commands :=
  (guards (p.qs x) (tops p.alph)).flatMap fun r =>
    (p.step (x,r)).toList.map fun a => (r,a)

def tests : Rows :=
  rowSet (p.qs x) (tops p.alph) (guards (p.qs x) (tops p.alph)) (commands p x)

end Amplify.Raw
