import Amplify.Correlation
import Amplify.ExtraCQCurve

noncomputable section
namespace Amplify.Fixed.Impl
open Finset

inductive Test (K : Type) where
  | fd (x y : Finset K)
  | mi (x y : Finset K)
  | tc (x : Fin 17 → Finset K)

variable {L K : Type} [SemilatticeSup L] [OrderBot L]
def Test.val (H : L → ℝ) (v : K → L) : Test K → ℝ
  | .fd x y => condH H (x.sup v) (y.sup v)
  | .mi x y => Amplify.mi H (x.sup v) (y.sup v)
  | .tc x => Amplify.tc H univ (fun i => (x i).sup v)

def stat (H : L → ℝ) (v : K → L) (s : Bool → Fin 17 → Test K) (z : Bool) :=
  ∑ c, Test.val H v (s z c)

end Amplify.Fixed.Impl
