import Amplify.UTCopy
import Amplify.UTMoving

/-! Forward half of the local computation lemma. We use one extension for
all sites, states, stack contents and legal transitions in a window. -/
noncomputable section
namespace Amplify.UT
open Finset
variable {Q A I L W : Type} {T : U.Table Q A I}
    [SemilatticeSup L] [OrderBot L] [SemilatticeSup W] [OrderBot W]
    {H : L → ℝ} {G : W → ℝ} {v : U.Values T L} {δ : ℝ} {N : ℕ}

theorem in_window {z : ℤ} {r : U.Rule Q A} {s : St A}
    (a : U.Fits N r.both z s) (b : -(N:ℤ) ≤ r.dest z) (c : r.dest z ≤ N) :
    Fits (-(N:ℤ)) N r z s := by
  refine ⟨mem_Icc.mpr ⟨a.1,a.2.1⟩,?_,?_⟩
  · intro d act n hn
    obtain ⟨l,h⟩ := a.2.2 d act
    obtain ⟨p,q,_⟩ := a
    cases d <;> simp [loc,offset,mem_Icc] at l h ⊢ <;> omega
  · intro m
    simpa only [U.Rule.dest,if_pos m] using mem_Icc.mpr (show
      -(N:ℤ) ≤ r.dest z ∧ r.dest z ≤ N from ⟨b,c⟩)

variable [Fintype Q] [Fintype A] [Fintype I]

def trace (C : Copy H G (packets v) (-(N:ℤ)-1) ((N:ℤ)+1))
    (sh : Shannon H) (sg : Shannon G) (nn : 0 ≤ δ) (ok : U.Laws (U.bound H δ) v) :
    U.Trace T δ (U.frameSum H v) (U.read H v) N where
  d := C.board.total G
  bounds b z q s p := C.cap sh sg b z q s (by have := p.1; omega) (by have := p.2.1; omega)
  read q := C.board_read q (by omega) (by omega)
  entry z s e hs := (C.inBounds (a:=-(N:ℤ)) (b:=N) ok (by omega) (by omega)).entry sg
    (mem_Icc.mpr ⟨hs.1,hs.2.1⟩) e
  step i z s t h hs hl hr := by
    have p := in_window (r:=T.rule i) hs hl hr
    have b := C.inBounds (a:=-(N:ℤ)) (b:=N) ok (by omega) (by omega)
    exact b.bound sg nn (C.spatial sh ok (by omega) (by omega)) p
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

end Amplify.UT

namespace Amplify.U
variable {Q A I : Type} [Fintype Q] [Fintype A] [Fintype I]
    {T : Table Q A I} {δ : ℝ}

theorem entropy_trace {X : Type} [Fintype X] {μ : Law X} {v : Values T (Obs X)}
    (nn : 0 ≤ δ) (laws : Laws (bound μ.H δ) v) (N : ℕ) :
    Nonempty (Trace T δ (frameSum μ.H v) (read μ.H v) N) := by
  obtain ⟨C⟩ := Chain.exists_chain μ (UT.packets v) (-(N:ℤ)-1) ((N:ℤ)+1) (by omega)
  exact ⟨UT.trace (UT.ofLaw C) μ.shannon C.law.shannon nn laws⟩

theorem rank_trace {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {v : Values T (Submodule K V)} (nn : 0 ≤ δ) (laws : Laws (bound Rank.H δ) v) (N : ℕ) :
    Nonempty (Trace T δ (frameSum Rank.H v) (read Rank.H v) N) := by
  obtain ⟨C⟩ := Rank.Chain.exists_chain (UT.packets v) (-(N:ℤ)-1) ((N:ℤ)+1) (by omega)
  exact ⟨UT.trace (UT.ofRank C) Rank.shannon Rank.shannon nn laws⟩

end Amplify.U
