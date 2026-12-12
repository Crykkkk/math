import Amplify.FixImplTests

/-! The two endpoint experiments of each adjacent pair in the finite
chain simultaneously realize every required source, mask and readout
test on that edge. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

structure Board (M : Machine Q A) (L : Type) where
  u : ℤ → Site M L
  e : ℤ → Bool → Edge M L

variable [Fintype Q] [Fintype A] [SemilatticeSup L] [OrderBot L]

structure At (B : Cost L) (a : A) (w : Board M L) (z : ℤ) : Prop where
  single : SiteLaw B (w.u z)
  bridge : ∀ i, BridgeLaw B (w.u z) (w.u (z+offset i)) (w.e z i) i
  root : ∀ (r : Tag M) c, RootLaw B a (w.u z) (w.u (z+offset r.dir)) (w.e z r.dir)
    (w.e (z+offset r.dir) (!r.dir)) r c
  push : ∀ (r : Tag M) c, PushLaw B a (w.u z) (w.u (z+offset (!r.dir))) (w.e z (!r.dir)) r c
  tail : ∀ r c i, TailLaw B (w.u z) (w.u (z+offset i)) (w.e z i) r c i

def packets (v : Values M L) (z : Bool) := packet (site v z)

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : Values M (Obs Ω)} {lo hi : ℤ}
    (C : Chain μ (packets v) lo hi)

def board : Board M (Obs C.Γ) where
  u z := Obs.pull (C.ev z) ∘ site v (parity z)
  e z i := Obs.pull (C.ev (Unfold.left z i)) ∘ edge v (parity z)

theorem board_packet : (fun z => packet ((board C).u z)) = C.site := by
  funext z
  exact ((pull (C.ev z)).join univ (site v (parity z))).symm

theorem board_succ (z : ℤ) (h₀ : lo ≤ z) (h₁ : z < hi) :
    (board C).u (z+1) = (pull (C.ev z)).f ∘ site v (parity (z+1)) := by
  funext i
  exact (C.next_le z h₀ h₁ _ (le_sup (f:=site v (parity (z+1))) (mem_univ i))).symm

theorem board_pair (z : ℤ) (h₀ : lo < z) (h₁ : z < hi) (i : Bool) :
    ∃ g : JoinMap (Obs Ω) (Obs C.Γ),
      (∀ δ, g.pre (bound C.law.H δ) = bound μ.H δ) ∧
      (board C).u z = g.f ∘ site v (parity z) ∧
      (board C).u (z+offset i) = g.f ∘ site v (!(parity z)) ∧
      (board C).e z i = g.f ∘ edge v (parity z) ∧
      (board C).e (z+offset i) (!i) = g.f ∘ edge v (!(parity z)) := by
  have he : Unfold.left (z+offset i) (!i) = Unfold.left z i := by
    cases i <;> simp [Unfold.left,offset]
    omega
  have hl : lo ≤ Unfold.left z i := by cases i <;> simp [Unfold.left] <;> omega
  have hh : Unfold.left z i ≤ hi := by cases i <;> simp [Unfold.left] <;> omega
  refine ⟨pull (C.ev (Unfold.left z i)),pre_bound (C.marginal _ hl hh),?_,?_,rfl,?_⟩
  · cases i
    · simpa [Unfold.left] using board_succ C (z-1) (by omega) (by omega)
    · rfl
  · rw [← parity_offset z i]
    cases i
    · rfl
    · exact board_succ C z h₀.le h₁
  · simp only [board,he,parity_offset,pull]

theorem board_at {δ : ℝ} (ok : Laws (bound μ.H δ) a v)
    (z : ℤ) (h₀ : lo < z) (h₁ : z < hi) : At (bound C.law.H δ) a (board C) z := by
  constructor
  · apply ((pull (C.ev z)).single (bound C.law.H δ) (site v (parity z))).mp
    rw [pre_bound (C.marginal z h₀.le h₁.le)]
    exact ok.single _
  · intro i
    obtain ⟨g,pre,u,v,e,_⟩ := board_pair C z h₀ h₁ i
    rw [u,v,e,← g.bridge,pre]
    exact ok.bridge _ _
  · intro r c
    obtain ⟨g,pre,u,v,e,f⟩ := board_pair C z h₀ h₁ r.dir
    rw [u,v,e,f,← g.root,pre]
    exact ok.root _ _ _
  · intro r c
    obtain ⟨g,pre,u,v,e,_⟩ := board_pair C z h₀ h₁ (!r.dir)
    rw [u,v,e,← g.push,pre]
    exact ok.push _ _ _
  · intro r c i
    obtain ⟨g,pre,u,v,e,_⟩ := board_pair C z h₀ h₁ i
    rw [u,v,e,← g.tail,pre]
    exact ok.tail _ _ _ _

end Amplify.Fixed.Impl
