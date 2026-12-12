import Amplify.Template

/-! The local tests of the information inequality, grouped by their support.
The real number ε is a common upper bound for each individual test. -/
noncomputable section
namespace Amplify

variable {Q A L : Type} [SemilatticeSup L] [OrderBot L]

def frameTC (h : L → ℝ) (u : Site Q A L) : ℝ :=
  h (u (.frame 0)) + h (u (.frame 1)) + h (u (.frame 2)) - h (frames u)

structure SiteOK [Fintype Q] [Fintype A] (h : L → ℝ) (ε : ℝ) (u : Site Q A L) : Prop where
  tc : frameTC h u ≤ ε
  all : condH h (packet u) (frames u) ≤ ε
  state : ∀ j q, condH h (u (.state j q)) (u (.frame j)) ≤ ε
  digit : ∀ j i a, condH h (u (.digit j i a)) (u (.frame j)) ≤ ε
  aux : ∀ j i, condH h (u (.aux j i)) (u (.frame j)) ≤ ε

structure BridgeOK (h : L → ℝ) (ε : ℝ) (u v : Site Q A L) (e : Edge Q A L)
    (i : Bool) : Prop where
  d : ∀ j, condH h (e (.d j i)) (u (.frame j) ⊔ v (.frame j)) ≤ ε
  l : ∀ j, condH h (v (.aux j i)) (e (.d j i)) ≤ ε

/-- u is the old root site and v the new root site. -/
structure RootOK (h : L → ℝ) (ε : ℝ) (u v : Site Q A L) (e f : Edge Q A L)
    (r : Guard Q A) (a : Act Q A) (c : Col) : Prop where
  jointMI : mi h (e (.t r c) ⊔ u (.w r c)) (src u c ⊔ src v c) ≤ ε
  jointFD : condH h (e (.t r c) ⊔ u (.w r c)) (frames u ⊔ frames v) ≤ ε
  decode : condH h (src u c) (guardPair u r c ⊔ v (.frame c) ⊔ e (.t r c)) ≤ ε
  state : condH h (v (.state c a.q)) (guardPair u r c ⊔ e (.t r c)) ≤ ε
  newTop : condH h (v (.digit c (!a.s) (some a.b))) (guardPair u r c ⊔ e (.t r c)) ≤ ε
  oldTop : condH h (u (.digit c (!a.s) (r.2 (!a.s)))) (guardPair u r c ⊔ u (.w r c)) ≤ ε
  firstD : condH h (f (.d c (!a.s))) (e (.t r c) ⊔ u (.w r c)) ≤ ε
  emptyPop : r.2 a.s = none →
    condH h (v (.digit c a.s none)) (guardPair u r c ⊔ e (.t r c)) ≤ ε
  nonemptyPop : r.2 a.s ≠ none →
    condH h (v (.p r c a.s)) (guardPair u r c ⊔ e (.t r c) ⊔ pairD e c a.s) ≤ ε

/-- u is the old root site and v is on the pushing side of u. -/
def PushOK (h : L → ℝ) (ε : ℝ) (u v : Site Q A L) (e : Edge Q A L)
    (r : Guard Q A) (a : Act Q A) (c : Col) : Prop :=
  condH h (e (.d c (!a.s)))
    (guardPair u r c ⊔ u (.w r c) ⊔ v (.p r c (!a.s)) ⊔ pairD e c (!a.s)) ≤ ε

structure TailOK (h : L → ℝ) (ε : ℝ) (u v : Site Q A L) (e : Edge Q A L)
    (r : Guard Q A) (c : Col) (i : Bool) : Prop where
  maskMI : mi h (u (.p r c i)) (src u c) ≤ ε
  maskFD : condH h (u (.p r c i)) (frames u) ≤ ε
  digit : ∀ b, condH h (u (.digit c i b))
    (u (.p r c i) ⊔ pairL u c i ⊔ pairR u c i b) ≤ ε
  d : condH h (e (.d c i))
    (u (.p r c i) ⊔ v (.p r c i) ⊔ pairL u c i ⊔ pairD e c i) ≤ ε

structure Good [Fintype Q] [Fintype A] (M : Machine Q A) (v : Template Q A L)
    (h : L → ℝ) (ε : ℝ) : Prop where
  indep : mi h (packet (site v false)) (packet (site v true)) ≤ ε
  single : ∀ z, SiteOK h ε (site v z)
  bridge : ∀ z i, BridgeOK h ε (site v z) (site v (!z)) (edge v z) i
  root : ∀ z r a c, M.action r = some a →
    RootOK h ε (site v z) (site v (!z)) (edge v z) (edge v (!z)) r a c
  push : ∀ z r a c, M.action r = some a →
    PushOK h ε (site v z) (site v (!z)) (edge v z) r a c
  tail : ∀ z r a c i, M.action r = some a →
    TailOK h ε (site v z) (site v (!z)) (edge v z) r c i

end Amplify
