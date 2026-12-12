import Amplify.FixedDigits
import Amplify.FixedFrames
import Amplify.FixedRectRun
import Amplify.ExtraCQCurve
import Amplify.Complete

/-! Interfaces still needed to instantiate the fixed-variable proof.
Neither interface assumes a correct many-one reduction, validity, or a
strict counterexample. Both concern the SAME three syntactic forms. -/
noncomputable section
namespace Amplify.Fixed
open CQ.Code Classical
variable {Q A : Type} (M : Machine Q A) (a : A)
    (P B Z : Curve.Form)

def Live (n N : ℕ) := ∀ t < N, M.action (path M a n t).guard ≠ none

def Rectangles (n N : ℕ) (δ z c d F : ℝ) : Prop :=
  ∃ (V : Type) (_ : SemilatticeSup V) (_ : OrderBot V) (H : V → ℝ),
    Shannon H ∧ Nonempty (Rect.Path H δ n N z c d F)

/-- For every law, the boundary readings must be fixed before choosing
the finite extension. Apply both orientations of the template. -/
def Extends : Prop :=
  ∀ {X : Type} [Fintype X] (μ : Law X) (v : ℕ → Obs X) (n : ℕ), 0 < n →
    ∃ δ z z' c c' d d' F : ℝ,
      0 ≤ δ ∧ 0 ≤ c ∧ 0 ≤ c' ∧
      Curve.form P μ v = c+c'+6*(4096*δ) ∧
      Curve.form B μ v = 3*(d+d') ∧ Curve.form Z μ v = z+z' ∧
      ∀ N, Live M a n N →
        Rectangles n N δ z c d F ∧ Rectangles n N δ z' c' d' F

/-- Realization must produce actual observations on the same binary
frame space, with arbitrary additional coordinates for the computation.
It is sufficient to handle finite flows with the specified boundary. -/
def Realizes : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (f : Flow M a),
    f.L 0 = 4^n → f.R 0 = 1 → 3*f.D + 4^n = 16^n →
    ∃ (E : Type) (_ : Fintype E) (_ : Fintype (Frame.Space (Frame.Family n E))) (v : ℕ → Obs (Frame.Space (Frame.Family n E))),
      (∀ i, Model.Stable (v i)) ∧
      Curve.form P (Law.uniform _) v = Frame.C n hn E ∧
      Curve.form B (Law.uniform _) v = Frame.B n E ∧
      Curve.form Z (Law.uniform _) v = Frame.Z n hn E

variable {M a P B Z}

theorem window_valid (p : Extends M a P B Z) (c : Curve.Program)
    (run : ¬ StopsOn M a (Encodable.encode c + 1)) : Curve.Valid P B Z c := by
  intro X fin μ v
  let n := Encodable.encode c + 1
  have pos : 0 < n := Nat.succ_pos _
  obtain ⟨δ,x,y,i,j,d,d',F,hδ,hi,hj,hP,hB,hZ,e⟩ := p μ v n pos
  have live (N) : Live M a n N :=
    fun t _ st => run ((stops_iff M a n).mpr ⟨t,st⟩)
  have a₁ : Rect.Paths δ n x i d F := fun N => (e N (live N)).1
  have a₂ : Rect.Paths δ n y j d' F := fun N => (e N (live N)).2
  rw [Curve.expression,hP,hB,hZ,Curve.u,Nat.cast_pow,Nat.cast_ofNat]
  exact sub_nonneg.mpr (Rect.parities pos hδ hi hj a₁ a₂)

theorem uniform_bad (f : Fresh M) (m : Realizes M a P B Z) (c : Curve.Program)
    (done : StopsOn M a (Encodable.encode c + 1)) : Curve.BadUniform P B Z c := by
  let n := Encodable.encode c + 1
  have pos : 0 < n := Nat.succ_pos _
  obtain ⟨w,s,t,u⟩ := make_flow f pos done
  obtain ⟨E,fin,fs,v,stable,p,b,z⟩ := m n pos w s t u
  refine ⟨_,fs,inferInstance,v,?_,stable⟩
  rw [Curve.expression,p,b,z,Curve.u,Nat.cast_pow,Nat.cast_ofNat]
  exact sub_neg.mpr (Frame.violation n pos E).2

theorem fixed_implication (f : Fresh M)
    (univ : ∀ c : Curve.Program, StopsOn M a (Encodable.encode c + 1) ↔ (c.eval 0).Dom)
    (p : Extends M a P B Z) (m : Realizes M a P B Z) :
    CoREComplete (Curve.Valid P B Z) ∧
    ∃ g : Curve.Program → Instance, Primrec g ∧ ∀ c,
      (schema (Curve.header P B Z)).Fits (g c) ∧ Restricted (g c) ∧
      (BagLe (g c) ↔ Nonhalting c) ∧ (SetLe (g c) ↔ Nonhalting c) := by
  have hv (c) (h : Nonhalting c) : Curve.Valid P B Z c := by
    intro X fin μ v
    exact window_valid p c (fun d => h ((univ c).mp d)) μ v
  have hb (c : Curve.Program) (h : (c.eval 0).Dom) := uniform_bad f m c ((univ c).mpr h)
  have e (c) : Curve.Valid P B Z c ↔ Nonhalting c := by
    refine ⟨fun w d => ?_,hv c⟩
    obtain ⟨X,fin,grp,v,lt,_⟩ := hb c d
    exact lt.not_ge (w _ _)
  obtain ⟨g,hg,h⟩ := Curve.fixed_reduction hv hb
  refine ⟨⟨ReductionCertificate.hardness (P:=Curve.Valid P B Z) Primrec.id e,?_⟩,g,hg,?_⟩
  · exact (ComputablePred.halting_problem_re 0).of_eq fun c =>
      not_not.symm.trans (not_congr (e c).symm)
  · intro c
    obtain ⟨fits,restricted,yes,no⟩ := h c
    exact ⟨fits,restricted,⟨fun y d => no d (set_of_bag _ y), yes⟩,
      ⟨fun y d => no d y,fun n => set_of_bag _ (yes n)⟩⟩


/-- More concrete sufficient condition using only tests on the Markov
extension. The chain itself is constructed here for every horizon. -/
def OnChains (M : Machine Q A) (a : A) (P B Z : Curve.Form) : Prop :=
  ∀ {X : Type} [Fintype X] (μ : Law X) (v : ℕ → Obs X) (n : ℕ), 0 < n →
    ∃ (U : Bool → Obs X) (δ z z' c c' d d' F : ℝ),
      mi μ.H (U false) (U true) ≤ δ ∧ 0 ≤ c ∧ 0 ≤ c' ∧
      Curve.form P μ v = c+c'+6*(4096*δ) ∧
      Curve.form B μ v = 3*(d+d') ∧ Curve.form Z μ v = z+z' ∧
      ∀ N, Live M a n N →
        ∀ C : Chain μ U (-((n:ℤ)+N+3)) ((n:ℤ)+N+3),
          Nonempty (Rect.Run M a C δ n N z c d F) ∧
          Nonempty (Rect.Run M a C δ n N z' c' d' F)

theorem extend_of_chain (p : OnChains M a P B Z) : Extends M a P B Z := by
  intro X fin μ v n hn
  obtain ⟨U,δ,z,z',i,i',d,d',F,h,hi,hi',hP,hB,hZ,r⟩ := p μ v n hn
  refine ⟨δ,z,z',i,i',d,d',F,(μ.shannon.mi_nonneg _ _).trans h,hi,hi',hP,hB,hZ,?_⟩
  intro N live
  obtain ⟨C⟩ := Chain.exists_chain μ U (-((n:ℤ)+N+3)) ((n:ℤ)+N+3) (by omega)
  obtain ⟨⟨r₀⟩,⟨r₁⟩⟩ := r N live C
  exact ⟨r₀.rectangles h,r₁.rectangles h⟩

/-- The two remaining obligations concern local implementation alone. -/
theorem of_implementation
    (build : ∀ {Q A : Type} [Fintype Q] [Fintype A] (M : Machine Q A) (a : A),
      Fresh M → ∃ P B Z : Curve.Form, OnChains M a P B Z ∧ Realizes M a P B Z) :
    ∃ P B Z : Curve.Form, CoREComplete (Curve.Valid P B Z) ∧
    ∃ g : Curve.Program → Instance, Primrec g ∧ ∀ c,
      (schema (Curve.header P B Z)).Fits (g c) ∧ Restricted (g c) ∧
      (BagLe (g c) ↔ Nonhalting c) ∧ (SetLe (g c) ↔ Nonhalting c) := by
  obtain ⟨Q,A,finQ,finA,M,a,fresh,h⟩ := unary_source
  obtain ⟨P,B,Z,p,m⟩ := build M a fresh
  exact ⟨P,B,Z,fixed_implication fresh h (extend_of_chain p) m⟩

end Amplify.Fixed
