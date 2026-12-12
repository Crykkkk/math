import Amplify.CQPositive
import Amplify.CQNegative

/-! One common weighted block, with independent detachment and gluing operations.
Every plan is evaluated on one database. In particular every logarithmic estimate
uses exactly the same probability distribution, regardless of the plan. -/
noncomputable section
namespace Amplify.Graph
open Classical CQ

variable {ι D Ω : Type}

inductive Op (ι : Type) where
  | idle
  | detach (S : Finset ι)
  | join (S : Finset ι)

abbrev Plan (ι : Type) := List (Op ι)

def cost : Op ι → ℕ
  | .idle | .detach _ => 1
  | .join _ => 2

def ok (M : List (Finset ι)) : Op ι → Prop
  | .detach S => S ∈ M
  | _ => True

def charge [Fintype Ω] (μ : Law Ω) (v : ι → Obs Ω) : Op ι → ℝ
  | .idle => 0
  | .detach S => μ.H (S.sup v)
  | .join S => - μ.H (S.sup v)

def rows (P : Plan ι) := (P.map cost).sum
def allowed (M : List (Finset ι)) (P : Plan ι) := ∀ a ∈ P, ok M a
def form [Fintype Ω] (μ : Law Ω) (v : ι → Obs Ω) (P : Plan ι) :=
  (P.map (charge μ v)).sum

def make (P N : List (Finset ι)) (r : ℕ) : Plan ι :=
  P.map Op.detach ++ N.map Op.join ++ List.replicate r .idle

theorem form_make [Fintype Ω] (μ : Law Ω) (v : ι → Obs Ω)
    (P N : List (Finset ι)) (r : ℕ) :
    form μ v (make P N r) = score μ v P N := by
  simp [make, form, score, linval, part, Function.comp_def, charge, sub_eq_add_neg,
    List.sum_neg]

variable (db : DB ι D) (M : List (Finset ι))

/-- Delete exactly one occurrence of the chosen auxiliary relation. -/
def rest (S : Finset ι) : DB ι D := { db with R := block db (M.erase S) }
def full : DB ι D := { db with R := block db M }

theorem rest_eq (S : Finset ι) (h : S ∈ M) :
    block (rest db M S) [S] = block db M := by
  funext x
  rw [block_cons,block_nil]
  change db.U S (proj S x) * block db (M.erase S) x = _
  rw [← block_cons]
  unfold block
  exact congrArg (db.R x * ·) ((List.perm_cons_erase h).map _).prod_eq.symm

variable [Fintype ι] [Fintype D]

def base := count (block db M)

/-- These are literal counts. The second sum in a detached block has fresh
variables. The glued count sums over two rows agreeing on S. -/
def one : Op ι → ℕ
  | .idle => base db M
  | .detach S => count (block db (M.erase S)) * count (db.U S)
  | .join S => count (star (full db M) [S])

def run (P : Plan ι) := (P.map (one db M)).prod

theorem one_bound (h : 0 < base db M) (a : Op ι) (ha : ok M a) :
    0 < one db M a ∧
    (cost a : ℝ) * Real.log (base db M) +
      charge (normal (block db M) h) (coord D) a ≤ Real.log (one db M a) := by
  cases a with
  | idle => simp [one, charge, cost, h]
  | detach S =>
    have e := query_bound (rest db M S) [S] []
    unfold valA at e
    rw [rest_eq db M S ha] at e
    specialize e h
    simpa [valB,star_nil,leaves,rest,score,linval,part,charge,cost,one,base] using e
  | join S =>
    have e := query_bound (full db M) [] [S]
    rw [block_nil] at e
    specialize e h
    simpa [valA,valB,leaves,score,linval,part,charge,cost,one,base,full,
      Real.log_pow,sub_eq_add_neg] using e

theorem run_bound (h : 0 < base db M) (P : Plan ι) (ha : allowed M P) :
    0 < run db M P ∧ (rows P : ℝ) * Real.log (base db M) +
      form (normal (block db M) h) (coord D) P ≤ Real.log (run db M P) := by
  induction P with
  | nil => simp [run,rows,form]
  | cons a P ih =>
    obtain ⟨ht,et⟩ := ih (fun b hb => ha _ (List.mem_cons_of_mem _ hb))
    obtain ⟨hp,ep⟩ := one_bound db M h a (ha _ List.mem_cons_self)
    change 0 < one db M a * run db M P ∧ _
    refine ⟨Nat.mul_pos hp ht,?_⟩
    rw [show run db M (a::P) = one db M a * run db M P by rfl, Nat.cast_mul,
      Real.log_mul (Nat.cast_pos.mpr hp).ne' (Nat.cast_pos.mpr ht).ne',
      show rows (a::P) = cost a + rows P by rfl, Nat.cast_add]
    simp only [form,List.map_cons,List.sum_cons] at et ⊢
    linarith only [et,ep]

variable [Fintype Ω] [AddCommGroup Ω] (v : ι → Obs Ω)
  (hr : ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y)

theorem image_pos : 0 < base (imageDB v) M := by
  rw [base,block_image]
  exact image_count_pos _

include hr
theorem one_exact (a : Op ι) :
    0 < one (imageDB v) M a ∧
    Real.log (one (imageDB v) M a) = (cost a : ℝ) * Real.log (base (imageDB v) M) +
      charge (Law.uniform Ω) v a := by
  cases a with
  | idle => simp [one,charge,cost,image_pos]
  | detach S =>
    obtain ⟨_,h,e⟩ := image_gap v hr [S] []
    simpa [one,cost,charge,base,block_image,valA,valB,leaves,score,linval,part] using And.intro h e
  | join S =>
    obtain ⟨_,h,e⟩ := image_gap v hr [] [S]
    have ef : full (imageDB v) M = imageDB v := by simp [full, block_image]
    simpa [one,ef,cost,charge,base,block_image,valA,valB,leaves,score,linval,part,
      Real.log_pow,sub_eq_add_neg] using And.intro h e

theorem run_exact (P : Plan ι) :
    0 < run (imageDB v) M P ∧
    Real.log (run (imageDB v) M P) = (rows P : ℝ) * Real.log (base (imageDB v) M) +
      form (Law.uniform Ω) v P := by
  induction P with
  | nil => simp [run,rows,form]
  | cons a P ih =>
    obtain ⟨ht,et⟩ := ih
    obtain ⟨hp,ep⟩ := one_exact M v hr a
    refine ⟨Nat.mul_pos hp ht,?_⟩
    rw [show run (imageDB v) M (a::P) =
      one (imageDB v) M a * run (imageDB v) M P by rfl, Nat.cast_mul,
      Real.log_mul (Nat.cast_pos.mpr hp).ne' (Nat.cast_pos.mpr ht).ne',ep,et,
      show rows (a::P) = cost a + rows P by rfl,Nat.cast_add]
    simp only [form,List.map_cons,List.sum_cons]
    ring

end Amplify.Graph
