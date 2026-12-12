import Amplify.Base

/-! A signed integer combination, encoded with one term per occurrence. -/
noncomputable section
namespace Amplify

variable {ι L : Type} [SemilatticeSup L] [OrderBot L]

def part (h : L → ℝ) (v : ι → L) (P : List (Finset ι)) : ℝ :=
  (P.map (fun S => h (S.sup v))).sum

def linval (h : L → ℝ) (v : ι → L) (P N : List (Finset ι)) : ℝ :=
  part h v P - part h v N

def score {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : ι → Obs Ω)
    (P N : List (Finset ι)) : ℝ :=
  linval μ.H v P N

end Amplify
