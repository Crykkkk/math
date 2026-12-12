import Amplify.USyntax
import Amplify.UTrace

/-! The actual integer coefficient vectors of Lemma 2, including the total
frame cost and the defect. The template can be used with any finite table. -/
noncomputable section
namespace Amplify.U
open Finset Classical
variable {Q A I L : Type} {T : Table Q A I}

def readRow (T : Table Q A I) (q : Q) : Form (Key T) :=
  ∑ c : Column, (Test.fd (site (single T) false (.x c))
    (site (single T) false (.state c q) ⊔ site (single T) false (.digit c true none))).form
def frameRow (T : Table Q A I) : Form (Key T) :=
  ∑ z : Bool, ∑ c : Column, atom (site (single T) z (.x c))

variable [Fintype Q] [Fintype A] [Fintype I]
def tests (T : Table Q A I) := univ.filter (needed T)
def defect (T : Table Q A I) : Form (Key T) := ∑ t ∈ tests T, t.form

variable [SemilatticeSup L] [OrderBot L]
variable (H : L → ℝ) (v : Values T L)
theorem eval_read (q : Q) : eval (readRow T q) (profile H v) = read H v q := by
  simp only [readRow, eval_sum, Test.eval_form, Test.val, single, site, read,
    show ∀ x y : Finset (Key T), x ⊔ y = x ∪ y from fun _ _ => rfl, sup_union, sup_singleton]
theorem eval_frame : eval (frameRow T) (profile H v) = frameSum H v := by
  simp only [frameRow,eval_sum,eval_atom,frameSum,profile,site,single,sup_singleton]
theorem eval_defect : eval (defect T) (profile H v) =
    ∑ t ∈ tests T, t.val H v := by simp only [defect,eval_sum,Test.eval_form]

variable {H} (sh : Shannon H)
include sh

theorem compile_upper :
    0 ≤ eval (defect T) (profile H v) ∧
      Laws (bound H (eval (defect T) (profile H v))) v := by
  rw [eval_defect, ← needs_iff]
  exact ⟨sum_nonneg fun t _ => t.nonneg sh v, fun t ht =>
    single_le_sum (fun a _ => a.nonneg sh v) (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem compile_zero (h : Laws (bound H 0) v) :
    eval (defect T) (profile H v) = 0 := by
  rw [eval_defect]
  exact sum_eq_zero fun t ht => le_antisymm
    ((needs_iff H v 0).mpr h t (mem_filter.mp ht).2) (t.nonneg sh v)

end Amplify.U
