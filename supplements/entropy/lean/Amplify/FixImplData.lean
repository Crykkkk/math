import Amplify.FixedBridge
import Amplify.FixImplTest

/-! Finite names and placement equations shared by the chain extension and
the binary model. A live execution instruction is indexed by its guard.
The right-only exits of J and R use separate masks. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

inductive State (Q : Type) where
  | load | back | run (q : Q)
  deriving Fintype

abbrev Exec (M : Machine Q A) := {g : Guard Q A // M.action g ≠ none}
def act (g : Exec M) : Act Q A := (M.action g.val).get (Option.isSome_iff_ne_none.mpr g.property)
theorem act_eq (g : Exec M) : M.action g.val = some (act g) :=
  (Option.some_get _).symm

inductive Tag (M : Machine Q A) where
  | load (top : Option A)
  | back (entry : Bool)
  | run (g : Exec M)
  deriving Fintype

namespace Tag

def k : Tag M → ℕ | .load _ => 4 | .back _ => 1 | .run _ => 2
def l : Tag M → ℕ | .load _ => 2 | .back _ => 16 | .run _ => 1
def pat (r : Tag M) : Pattern r.k r.l := consecutive _ _ (by cases r <;> simp [k,l])
def dir : Tag M → Bool | .load _ => false | .back _ => true | .run g => (act g).s
def both : Tag M → Bool | .back _ => false | _ => true
def old : Tag M → State Q
  | .load _ => .load
  | .back e => if e then .run M.init else .back
  | .run g => .run g.val.1
def popTop (a : A) : Tag M → Option A
  | .load _ => none
  | .back _ => some a
  | .run g => g.val.2 (act g).s
def keepTop : Tag M → Option A
  | .load b => b
  | .back _ => none
  | .run g => g.val.2 (!(act g).s)
def write (a : A) : Tag M → A
  | .run g => (act g).b
  | _ => a
def new : (r : Tag M) → Fin r.l → State Q
  | .load _, j => if j = (0 : Fin 2) then .load else .run M.init
  | .back _, _ => .back
  | .run g, _ => .run (act g).q
end Tag

abbrev Port (M : Machine Q A) := (r : Tag M) × Column × Fin r.l
def port (r : Tag M) (c : Column) (j : Fin r.l) : Port M := ⟨r,c,j⟩

inductive SiteKey (M : Machine Q A) where
  | x (c : Column)
  | state (c : Column) (q : State Q)
  | digit (c : Column) (i : Bool) (d : Option A)
  | aux (c : Column) (i : Bool)
  | w (p : Port M)
  | p (u : Port M) (i : Bool)
  deriving Fintype

inductive EdgeKey (M : Machine Q A) where
  | d (c : Column) (i : Bool)
  | t (u : Port M)
  deriving Fintype

abbrev Key (M : Machine Q A) := Bool × (SiteKey M ⊕ EdgeKey M)
abbrev Values (M : Machine Q A) (L : Type) := Key M → L
abbrev Site (M : Machine Q A) (L : Type) := SiteKey M → L
abbrev Edge (M : Machine Q A) (L : Type) := EdgeKey M → L

def site (v : Values M L) (z : Bool) : Site M L := fun i => v (z,.inl i)
def edge (v : Values M L) (z : Bool) : Edge M L := fun i => v (z,.inr i)

structure Cost (L : Type) where
  fd : L → L → Prop
  mi : L → L → Prop
  tc : (Column → L) → Prop

variable [SemilatticeSup L] [OrderBot L]
def bound (H : L → ℝ) (δ : ℝ) : Cost L :=
  ⟨fun x y => condH H x y ≤ δ, fun x y => mi H x y ≤ δ, fun f => tc H univ f ≤ δ⟩

def frames (u : Site M L) := univ.sup (fun c => u (.x c))
def src (u : Site M L) (r : Tag M) (c : Column) :=
  univ.sup (fun i => u (.x (r.pat.src c i)))
def dst (u : Site M L) (r : Tag M) (c : Column) :=
  univ.sup (fun j => u (.x (r.pat.dst c j)))
def guard (a : A) (u : Site M L) (r : Tag M) (c : Column) :=
  univ.sup fun i => let s := r.pat.src c i
    u (.state s r.old) ⊔ u (.digit s r.dir (r.popTop a)) ⊔
      if r.both then u (.digit s (!r.dir) r.keepTop) else ⊥
def center (u : Site M L) (e : Edge M L) (r : Tag M) (c : Column) :=
  univ.sup fun j => e (.t (port r c j)) ⊔ if r.both then u (.w (port r c j)) else ⊥
def route (e : Edge M L) (r : Tag M) (c : Column) :=
  univ.sup fun j => e (.t (port r c j))
def srcD (e : Edge M L) (r : Tag M) (c : Column) (i : Bool) :=
  univ.sup fun b => e (.d (r.pat.src c b) i)
def srcL (u : Site M L) (r : Tag M) (c : Column) (i : Bool) :=
  univ.sup fun b => u (.aux (r.pat.src c b) i)
def srcR (u : Site M L) (r : Tag M) (c : Column) (i : Bool) (d : Option A) :=
  univ.sup fun b => u (.digit (r.pat.src c b) i d)
def masks (u : Site M L) (r : Tag M) (c : Column) (i : Bool) :=
  univ.sup fun j => u (.p (port r c j) i)

def SiteLaw (B : Cost L) (u : Site M L) : Prop :=
  B.tc (fun c => u (.x c)) ∧
  (∀ c q, B.fd (u (.state c q)) (u (.x c))) ∧
  ∀ c i b, B.fd (u (.digit c i b)) (u (.x c))

def BridgeLaw (B : Cost L) (u v : Site M L) (e : Edge M L) (i : Bool) : Prop :=
  (∀ c, B.fd (e (.d c i)) (u (.x c) ⊔ v (.x c))) ∧
  ∀ c, B.fd (v (.aux c i)) (e (.d c i))

def RootLaw (B : Cost L) (a : A) (u v : Site M L) (e f : Edge M L)
    (r : Tag M) (c : Column) : Prop :=
  B.mi (center u e r c) (src u r c ⊔ src v r c) ∧
  B.fd (center u e r c) (frames u ⊔ frames v) ∧
  B.fd (src u r c) (guard a u r c ⊔ route e r c ⊔ dst v r c) ∧
  ∀ j, let t := e (.t (port r c j))
        let w := u (.w (port r c j))
        let d := r.pat.dst c j
        let g := guard a u r c
        B.fd (v (.state d (r.new j))) (g ⊔ t) ∧
        (r.popTop a = none → B.fd (v (.digit d r.dir none)) (g ⊔ t)) ∧
        (r.popTop a ≠ none → B.fd (v (.p (port r c j) r.dir)) (g ⊔ t ⊔ srcD e r c r.dir)) ∧
        (r.both = true → B.fd (v (.digit d (!r.dir) (some (r.write a)))) (g ⊔ t) ∧
          B.fd (f (.d d (!r.dir))) (t ⊔ w) ∧ B.fd (u (.digit d (!r.dir) r.keepTop)) (g ⊔ w))

def PushLaw (B : Cost L) (a : A) (u v : Site M L) (e : Edge M L)
    (r : Tag M) (c : Column) : Prop :=
  r.both = true → ∀ j, B.fd (e (.d (r.pat.dst c j) (!r.dir)))
    (guard a u r c ⊔ u (.w (port r c j)) ⊔ v (.p (port r c j) (!r.dir)) ⊔ srcD e r c (!r.dir))

def TailLaw (B : Cost L) (u v : Site M L) (e : Edge M L)
    (r : Tag M) (c : Column) (i : Bool) : Prop :=
  (r.both = true ∨ i = r.dir) →
  B.mi (masks u r c i) (src u r c) ∧ B.fd (masks u r c i) (frames u) ∧
  ∀ j, let d := r.pat.dst c j
        let p := u (.p (port r c j) i)
        let q := v (.p (port r c j) i)
        (∀ b, B.fd (u (.digit d i b)) (p ⊔ srcL u r c i ⊔ srcR u r c i b)) ∧
        B.fd (e (.d d i)) (p ⊔ q ⊔ srcL u r c i ⊔ srcD e r c i)

variable [Fintype Q] [Fintype A]
def packet (u : Site M L) := univ.sup u

structure Laws (B : Cost L) (a : A) (v : Values M L) : Prop where
  indep : B.mi (packet (site v false)) (packet (site v true))
  single : ∀ z, SiteLaw B (site v z)
  bridge : ∀ z i, BridgeLaw B (site v z) (site v (!z)) (edge v z) i
  root : ∀ z r c, RootLaw B a (site v z) (site v (!z)) (edge v z) (edge v (!z)) r c
  push : ∀ z r c, PushLaw B a (site v z) (site v (!z)) (edge v z) r c
  tail : ∀ z r c i, TailLaw B (site v z) (site v (!z)) (edge v z) r c i

end Amplify.Fixed.Impl
