import Amplify.FixImplData

/-! The local tests commute with substitution in a finite join semilattice.
This one argument handles both compiling sets of variable names and
transporting a two-site marginal to the finite Markov extension. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

variable {V : Type} [SemilatticeSup L] [OrderBot L] [SemilatticeSup V] [OrderBot V]

structure JoinMap (L V : Type) [SemilatticeSup L] [OrderBot L]
    [SemilatticeSup V] [OrderBot V] where
  f : L → V
  pair : ∀ x y, f (x ⊔ y) = f x ⊔ f y
  empty : f ⊥ = ⊥

namespace JoinMap

variable (g : JoinMap L V)

theorem join {I : Type} (s : Finset I) (v : I → L) :
    g.f (s.sup v) = s.sup (fun i => g.f (v i)) := by
  induction s using Finset.induction_on with
  | empty => simp [g.empty]
  | insert i s hi ih => rw [sup_insert,sup_insert,g.pair,ih]

def pre (B : Cost V) : Cost L where
  fd x y := B.fd (g.f x) (g.f y)
  mi x y := B.mi (g.f x) (g.f y)
  tc v := B.tc (fun i => g.f (v i))

variable (B : Cost V) (u v : Site M L) (e f : Edge M L) (r : Tag M) (c : Column) (i : Bool)

theorem single : SiteLaw (g.pre B) u ↔ SiteLaw B (g.f ∘ u) := by
  simp only [SiteLaw,pre,Function.comp_apply]

theorem bridge : BridgeLaw (g.pre B) u v e i ↔
    BridgeLaw B (g.f ∘ u) (g.f ∘ v) (g.f ∘ e) i := by
  simp only [BridgeLaw,pre,Function.comp_apply,g.pair]

theorem root : RootLaw (g.pre B) a u v e f r c ↔
    RootLaw B a (g.f ∘ u) (g.f ∘ v) (g.f ∘ e) (g.f ∘ f) r c := by
  simp only [RootLaw,pre,Function.comp_apply,center,src,dst,frames,guard,route,srcD,
    g.pair,g.join,apply_ite g.f,g.empty]

theorem push : PushLaw (g.pre B) a u v e r c ↔
    PushLaw B a (g.f ∘ u) (g.f ∘ v) (g.f ∘ e) r c := by
  simp only [PushLaw,pre,Function.comp_apply,guard,srcD,g.pair,g.join,apply_ite g.f,g.empty]

theorem tail : TailLaw (g.pre B) u v e r c i ↔
    TailLaw B (g.f ∘ u) (g.f ∘ v) (g.f ∘ e) r c i := by
  simp only [TailLaw,pre,Function.comp_apply,masks,src,frames,srcL,srcR,srcD,g.pair,g.join]

variable [Fintype Q] [Fintype A]

theorem laws (v : Values M L) : Laws (g.pre B) a v ↔ Laws B a (g.f ∘ v) := by
  have he (z) : g.f (packet (site v z)) = packet (site (g.f ∘ v) z) := g.join _ _
  constructor
  · intro h
    exact ⟨by rw [← he,← he]; exact h.indep,fun z => (g.single B _).mp (h.single z),
      fun z i => (g.bridge B _ _ _ _).mp (h.bridge z i),
      fun z r c => (g.root B _ _ _ _ _ _).mp (h.root z r c),
      fun z r c => (g.push B _ _ _ _ _).mp (h.push z r c),
      fun z r c i => (g.tail B _ _ _ _ _ _).mp (h.tail z r c i)⟩
  · intro h
    refine ⟨?_,fun z => (g.single B _).mpr (h.single z),
      fun z i => (g.bridge B _ _ _ _).mpr (h.bridge z i),
      fun z r c => (g.root B _ _ _ _ _ _).mpr (h.root z r c),
      fun z r c => (g.push B _ _ _ _ _).mpr (h.push z r c),
      fun z r c i => (g.tail B _ _ _ _ _ _).mpr (h.tail z r c i)⟩
    change B.mi (g.f _) (g.f _)
    rw [he,he]
    exact h.indep

end JoinMap

def substitute {K : Type} [DecidableEq K] (v : K → L) : JoinMap (Finset K) L where
  f s := s.sup v
  pair _ _ := Finset.sup_union
  empty := Finset.sup_empty

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

def pull (f : Γ → Ω) : JoinMap (Obs Ω) (Obs Γ) where
  f := Obs.pull f
  pair := Obs.pull_sup f
  empty := Obs.pull_bot f

theorem pre_bound {μ : Law Ω} {ν : Law Γ} {f : Γ → Ω}
    (p : ChainGlue.Pres ν μ f) (δ : ℝ) :
    (pull f).pre (bound ν.H δ) = bound μ.H δ := by
  have he (u : Obs Ω) := p.H u
  have hs (v : Column → Obs Ω) :
      univ.sup (fun i => Obs.pull f (v i)) = Obs.pull f (univ.sup v) :=
    ((pull f).join univ v).symm
  unfold JoinMap.pre bound
  simp only [pull,condH,mi,tc,hs,← Obs.pull_sup,he]

end Amplify.Fixed.Impl
