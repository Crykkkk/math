import Amplify.UMQForm
import Amplify.UMSelect

/-! The tagged selector as an explicit integer matrix applied to the original profiles. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type}

variable {K : Type} [Fintype J]
variable (cost : Form K) (rows : Option (Option (Option J)) → Form K)
    (i : ℕ) (P : J → J → ℚ) (a : J → ℚ) (L G : ℕ)

def rational_out (j : J) : QForm K :=
  (∑ k, P j k • ((2:ℚ) • QForm.lift (rows (some (some (some k)))) - QForm.lift (rows none))) +
  a j • ((L:ℚ) • (QForm.lift (rows (some (some none))) -
    (2 * mark i) • QForm.lift (rows (some none)) +
    mark i ^ 2 • QForm.lift (rows none)) + (G:ℚ) • QForm.lift cost)

variable [Fintype K]

theorem rational_out_spec (x : Profile K) (j : J) :
    QForm.value (rational_out cost rows i P a L G j) x =
    out i P a L G (eval cost x) (fun k => eval (rows k) x) j := by
  simp only [rational_out,QForm.value_add,QForm.value_sum,QForm.value_sub,QForm.value_lift,
    QForm.value_smul,Rat.cast_natCast,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,out_apply]
  rw [mul_comm (a j:ℝ)]

theorem integral_spec (x : Profile K) :
    (fun j => eval (QForm.integral (rational_out cost rows i P a L G) j) x) =
    (QForm.common (rational_out cost rows i P a L G):ℝ) •
      out i P a L G (eval cost x) (fun k => eval (rows k) x) := by
  funext j
  rw [QForm.eval_integral,rational_out_spec]
  rfl

theorem integer_out_nat :
    ∃ (c : ℕ) (m : J → Form K), 0 < c ∧ ∀ x : Profile K,
      (fun j => eval (m j) x) =
        (c:ℝ) • out i P a L G (eval cost x) (fun k => eval (rows k) x) :=
  ⟨_,_,QForm.common_pos _,integral_spec cost rows i P a L G⟩

theorem integer_out :
    ∃ (c : ℝ) (m : J → Form K), 0 < c ∧ ∀ x : Profile K,
      (fun j => eval (m j) x) =
        c • out i P a L G (eval cost x) (fun k => eval (rows k) x) := by
  obtain ⟨c,m,hc,h⟩ := integer_out_nat cost rows i P a L G
  exact ⟨c,m,by positivity,h⟩

end Amplify.U.Select

