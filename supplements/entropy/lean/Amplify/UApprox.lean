import Amplify.URun
import Amplify.UTClosed
import Amplify.UMTree
import Amplify.UMExact

/-! Every finite horizon of the arithmetic and every tested execution
occur on a *single* common trace. The trace may vary with both cutoffs. -/
noncomputable section
namespace Amplify.U.Device
open Classical Finset Tree
variable {Q A B J : Type} [Fintype B] [Fintype J] {d : Device Q A B J}
    {δ F : ℝ} {empty : d.State → ℝ}

def approximation (m t : ℕ) (c : Trace d.table δ F empty (2*(m+t+1))) (nn : 0 ≤ δ) :
    Approx d.bit d.accepts d.budget δ F (fun i => empty (d.value i)) m t where
  W w i := atStack c w (d.value i)
  input w := atStack c w d.table.entry
  bounds w h i := c.bounds _ _ _ _ (inside (by omega) _)
  inp w h := c.bounds _ _ _ _ (inside (by omega) _)
  bad w h e := run_bound c nn t (by omega) e
  mass w h := by
    have a := charges c nn (w:=w) (by omega) none
    simpa only [Lmass,Rmass,leaf,table, nsmul_eq_mul,cost,mul_assoc] using a
  digit w h j := by
    have a := charges c nn (w:=w) (by omega) (some j)
    simpa only [Ldigit,Rdigit,leaf,nsmul_eq_mul,cost,mul_assoc,
      Nat.cast_mul,Nat.cast_ofNat] using a
  root := by
    funext i
    simpa only [atStack,List.length_nil,Nat.cast_zero,neg_zero,pile_nil] using c.read (d.value i)

variable [Fintype Q] [Fintype A]
set_option synthInstance.maxSize 2048
def rows (d : Device Q A B J) (j : Option J) := readRow d.table (d.value j)
def project (d : Device Q A B J) (g : Profile (Key d.table)) (j : Option J) :=
  eval (d.rows j) g

theorem approximate {g : Profile (Key d.table)} (h : Sound d.table g) (m t : ℕ) :
    Nonempty (Approx d.bit d.accepts d.budget (eval (defect d.table) g)
      (eval (frameRow d.table) g) (d.project g) m t) :=
  ⟨approximation m t (h.2.2 _).some h.1⟩

theorem evaluation [Nonempty B] {g : Profile (Key d.table)} (h : Sound d.table g) :
    0 ≤ eval (defect d.table) g ∧
    Near d.bit d.accepts d.budget (eval (defect d.table) g) (d.project g) ∧
    (eval (defect d.table) g = 0 → Hull (generators d.bit d.accepts) (d.project g)) := by
  have ap := approximate h
  refine ⟨h.1,near _ h.1 h.2.1 ap,fun hz => ?_⟩
  rw [hz] at ap
  exact exact_of_zero _ h.2.1 ap

end Amplify.U.Device
