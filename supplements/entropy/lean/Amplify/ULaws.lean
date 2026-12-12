import Amplify.UData

/-! The same tests and readouts are used on observations and on subspaces.
The two directed copies of an edge are read in a common two-site block. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I L : Type} {T : Table Q A I}
variable [SemilatticeSup L] [OrderBot L]

def SiteLaw (B : Cost L) (u : Site T L) : Prop :=
  B.tc (fun c => u (.x c)) ∧
  (∀ c q, B.fd (u (.state c q)) (u (.x c))) ∧
  (∀ c i b, B.fd (u (.digit c i b)) (u (.x c))) ∧
  (∀ c i, B.fd (u (.aux c i)) (u (.x c))) ∧
  ∀ c, B.fd (u (.digit c false none)) (u (.state c T.entry))

def BridgeLaw (B : Cost L) (u v : Site T L) (e : Edge T L) (s : Bool) : Prop :=
  (∀ c, B.fd (e (.d c s)) (u (.x c) ⊔ v (.x c))) ∧
  ∀ c, B.fd (v (.aux c s)) (e (.d c s))

def RootLaw (B : Cost L) (u v : Site T L) (e f : Edge T L) (i : I) (c : Column) : Prop :=
  let r := T.rule i
  r.moving = true →
  B.mi (center u e i c) (src u i c ⊔ src v i c) ∧
  B.fd (center u e i c) (frames u ⊔ frames v) ∧
  B.fd (src u i c) (guard u i c ⊔ route e i c ⊔ dst v i c) ∧
  ∀ j, let t := e (.t (port T i c j))
        let w := u (.w (port T i c j))
        let d := r.pat.dst c j
        let g := guard u i c
        B.fd (v (.state d (r.new j))) (g ⊔ t) ∧
        (r.pop = true → r.popTop = none → B.fd (v (.digit d r.dir none)) (g ⊔ t)) ∧
        (r.pop = true → r.popTop ≠ none → B.fd (v (.p (port T i c j) r.dir)) (g ⊔ t ⊔ srcD e i c r.dir)) ∧
        (r.push = true → B.fd (v (.digit d (!r.dir) (some r.write))) (g ⊔ t) ∧
          B.fd (f (.d d (!r.dir))) (t ⊔ w) ∧ B.fd (u (.digit d (!r.dir) r.keepTop)) (g ⊔ w))

def PushLaw (B : Cost L) (u v : Site T L) (e : Edge T L) (i : I) (c : Column) : Prop :=
  let r := T.rule i
  r.push = true → ∀ j, B.fd (e (.d (r.pat.dst c j) (!r.dir)))
    (guard u i c ⊔ u (.w (port T i c j)) ⊔ v (.p (port T i c j) (!r.dir)) ⊔ srcD e i c (!r.dir))

def StayLaw (B : Cost L) (u v : Site T L) (e : Edge T L) (i : I) (c : Column) : Prop :=
  let r := T.rule i
  r.moving = false →
  B.mi (stay u i c) (src u i c) ∧
  B.fd (stay u i c) (frames u) ∧
  B.fd (src u i c) (guard u i c ⊔ stay u i c ⊔ dst u i c) ∧
  ∀ j, let t := u (.t (port T i c j))
        let d := r.pat.dst c j
        let g := guard u i c
        B.fd (u (.state d (r.new j))) (g ⊔ t) ∧
        B.fd (u (.digit d true (r.top true))) (g ⊔ t) ∧
        B.fd (e (.d d true)) (g ⊔ t ⊔ v (.p (port T i c j) true) ⊔ srcD e i c true)

def TailLaw (B : Cost L) (u v : Site T L) (e : Edge T L)
    (i : I) (c : Column) (s : Bool) : Prop :=
  let r := T.rule i
  r.active s →
  B.mi (masks u i c s) (src u i c) ∧ B.fd (masks u i c s) (frames u) ∧
  ∀ j, let d := r.pat.dst c j
        let p := u (.p (port T i c j) s)
        let q := v (.p (port T i c j) s)
        (∀ b, B.fd (u (.digit d s b)) (p ⊔ srcL u i c s ⊔ srcR u i c s b)) ∧
        B.fd (e (.d d s)) (p ⊔ q ⊔ srcL u i c s ⊔ srcD e i c s)

def read (H : L → ℝ) (v : Values T L) (q : Q) :=
  ∑ c, condH H ((site v false) (.x c))
    ((site v false) (.state c q) ⊔ (site v false) (.digit c true none))

def frameSum (H : L → ℝ) (v : Values T L) :=
  ∑ z : Bool, ∑ c, H (site v z (.x c))

variable [Fintype Q] [Fintype A] [Fintype I]
def packet (u : Site T L) := univ.sup u

structure Laws (B : Cost L) (v : Values T L) : Prop where
  indep : B.mi (packet (site v false)) (packet (site v true))
  packets : ∀ z, B.fd (packet (site v z)) (frames (site v z))
  unused : ∀ z i c j, (T.rule i).moving = false → B.fd (edge v z (.t (port T i c j))) ⊥
  single : ∀ z, SiteLaw B (site v z)
  bridge : ∀ z s, BridgeLaw B (site v z) (site v (!z)) (edge v z) s
  root : ∀ z i c, RootLaw B (site v z) (site v (!z)) (edge v z) (edge v (!z)) i c
  push : ∀ z i c, PushLaw B (site v z) (site v (!z)) (edge v z) i c
  stationary : ∀ z i c, StayLaw B (site v z) (site v (!z)) (edge v z) i c
  tail : ∀ z i c s, TailLaw B (site v z) (site v (!z)) (edge v z) i c s

end Amplify.U
