import Amplify.USyntax

/-! Rational linear forms on the shared finite profile space. A single
positive integer clears an entire family of rows at once. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {K J : Type}

abbrev QForm (K : Type) := Finset K → ℚ

namespace QForm

def lift (f : Form K) : QForm K := fun s => (f s:ℚ)

variable [Fintype K]

def value (f : QForm K) (x : Profile K) := ∑ s, (f s:ℝ) * x s

theorem value_lift (f : Form K) (x : Profile K) : value (lift f) x = eval f x := by
  simp [value,lift,eval]

theorem value_add (f g : QForm K) (x : Profile K) : value (f+g) x = value f x + value g x := by
  simp [value,add_mul,sum_add_distrib]

theorem value_sub (f g : QForm K) (x : Profile K) : value (f-g) x = value f x - value g x := by
  simp [value,sub_mul,sum_sub_distrib]

theorem value_smul (c : ℚ) (f : QForm K) (x : Profile K) :
    value (c • f) x = (c:ℝ) * value f x := by
  simp [value,mul_assoc,Finset.mul_sum]

theorem value_sum (s : Finset J) (f : J → QForm K) (x : Profile K) :
    value (∑ j ∈ s, f j) x = ∑ j ∈ s, value (f j) x := by
  induction s using Finset.induction_on with
  | empty => simp [value]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,value_add,ih]

variable [Fintype J]

def common (f : J → QForm K) := ∏ j, ∏ s, (f j s).den

def integral (f : J → QForm K) (j : J) : Form K :=
  fun s => (f j s).num * ((common f / (f j s).den : ℕ) : ℤ)

theorem common_pos (f : J → QForm K) : 0 < common f :=
  prod_pos (fun _ _ => prod_pos (fun _ _ => Rat.den_pos _))

theorem den_dvd (f : J → QForm K) (j : J) (s : Finset K) : (f j s).den ∣ common f :=
  dvd_trans (dvd_prod_of_mem (fun t => (f j t).den) (mem_univ s))
    (dvd_prod_of_mem (fun k => ∏ t, (f k t).den) (mem_univ j))

theorem integral_eq (f : J → QForm K) (j : J) (s : Finset K) :
    (integral f j s:ℚ) = (common f:ℚ) * f j s := by
  simp only [integral,Int.cast_mul,Int.cast_natCast]
  rw [← Rat.den_mul_eq_num (f j s),mul_right_comm,← Nat.cast_mul,Nat.mul_div_cancel' (den_dvd _ _ _)]

theorem eval_integral (f : J → QForm K) (j : J) (x : Profile K) :
    eval (integral f j) x = (common f:ℝ) * value (f j) x := by
  have e : lift (integral f j) = (common f:ℚ) • f j := by
    funext s
    exact integral_eq f j s
  rw [← value_lift,e,value_smul,Rat.cast_natCast]

end QForm
end Amplify.U
