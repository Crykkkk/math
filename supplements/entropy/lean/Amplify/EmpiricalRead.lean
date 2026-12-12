import Amplify.Sign
import Amplify.EmpiricalCode
import Amplify.CQBase

/-! Decode arbitrary lists of empirical observations, including repeated
coordinates and rows of zero weight. Only a strictly positive total weight
is required, and the comparison checks that condition itself. -/

noncomputable section
namespace Amplify.Empirical

private def wt (t : TapeData) (x : Fin t.1) := weight t x.val

private def obs (t : TapeData) (i : ℕ) :=
  Obs.read (fun x : Fin t.1 => symbol t i x.val)

private theorem list_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

private theorem list_prod (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  rw [← List.prod_toFinset f List.nodup_range, List.toFinset_range, Finset.prod_range]

private theorem denom_eq (t : TapeData) : denom t = size (wt t) :=
  list_sum _ _

private theorem value_eq (t : TapeData) (s : List ℕ) (x y : Fin t.1) :
    value t s x.val = value t s y.val ↔ Obs.rel (s.toFinset.sup (obs t)) x y := by
  simp only [value, List.map_inj_left, CQ.rel_fin_sup, List.mem_toFinset, obs, Obs.rel_read]

private theorem freq_eq (t : TapeData) (s : List ℕ) (x : Fin t.1) :
    freq t s x.val = fiber (wt t) (s.toFinset.sup (obs t)) x := by
  classical
  rw [freq, list_sum, fiber]
  apply Finset.sum_congr rfl
  intro y _
  exact if_congr (value_eq t s x y) rfl rfl

private theorem prodOne_eq (t : TapeData) (s : List ℕ) :
    prodOne t s = factor (wt t) (s.toFinset.sup (obs t)) := by
  rw [prodOne, list_prod, factor]
  apply Finset.prod_congr rfl
  intro x _
  exact congrArg (· ^ weight t x.val) (freq_eq t s x)

private theorem lower_eq (t : TapeData) (p : List (List ℕ)) :
    lower t p = down (wt t) (obs t) (p.map List.toFinset) := by
  simp only [lower, down, List.map_map, Function.comp_def]
  exact congrArg List.prod (List.map_congr_left (fun s _ => prodOne_eq t s))

private theorem upper_eq (t : TapeData) (p : List (List ℕ)) :
    upper t p = up (size (wt t)) (p.map List.toFinset) := by
  simp only [upper, up, denom_eq, List.length_map]

theorem check_spec (F : EncodedInequality) (t : TapeData) :
    check F t = true ↔ ∃ h : 0 < size (fun x : Fin t.1 => weight t x.val),
      score (law (fun x : Fin t.1 => weight t x.val) h)
        (fun i => Obs.read (fun x : Fin t.1 => symbol t i x.val))
        (F.2.1.map List.toFinset) (F.2.2.map List.toFinset) < 0 := by
  change check F t = true ↔ ∃ h : 0 < size (wt t),
    score (law (wt t) h) (obs t) (F.2.1.map List.toFinset) (F.2.2.map List.toFinset) < 0
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, denom_eq, lower_eq, upper_eq,
    negative_iff, exists_prop]

end Amplify.Empirical
