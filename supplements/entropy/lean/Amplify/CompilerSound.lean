import Amplify.CompilerSpec
import Amplify.CompilerRow
import Amplify.CompilerLabel
import Amplify.Amplification
import Amplify.Model

/-! Semantics of the compiler on natural-number tables. The alphabet and
finite-state type only enter the proof of correctness. The output itself
uses numeric names and lists of numeric terms. -/
namespace Amplify.Raw

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

def code : EncodedInequality := output (tests p x) (initial (p.init x))

theorem code_wellFormed : (code p x).WellFormed := output_wf _ _

theorem code_score {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : ℕ → Obs Ω) :
    score μ v ((code p x).2.1.map List.toFinset) ((code p x).2.2.map List.toFinset) =
    288 * Compiler.total μ.H v ((tests p x).map readRow) - seed (M x) (unpack p x v) μ.H := by
  rw [code, output_score, initial_spec]

variable [∀ x, Fintype (Q x)] [Fintype A]

theorem code_valid (h : ¬ (M x).Stops) : (code p x).Valid := by
  intro Ω f μ v
  rw [code_score]
  exact sub_nonneg.mpr (nonhalting_bound h (Compiler.total_nonneg μ.shannon v _)
    ((tests_spec p x).mp (Compiler.covered_total μ.shannon v _)))

theorem code_bad (h : (M x).Stops) : (code p x).BadUniform := by
  obtain ⟨Ω,f,g,t,ok,pos,stable⟩ := haltingModelUniform (M x) h
  obtain ⟨v,hv,hr⟩ := extend_stable p x t stable
  change unpack p x v = t at hv
  refine ⟨Ω,f,g,v,?_,hr⟩
  rw [← hv] at ok pos
  rw [code_score, Compiler.total_zero (Law.uniform Ω).shannon ((tests_spec p x).mpr ok),
    mul_zero, zero_sub]
  exact neg_neg_of_pos pos

end Amplify.Raw
