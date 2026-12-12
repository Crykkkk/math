import Amplify.EmpiricalWrite
import Amplify.EmpiricalRead
import Amplify.EmpiricalPrim
import Amplify.UCAffine
import Amplify.UTGenerators

/-! Effective approximation by normalized empirical entropy. All comparisons
are integer products. The enumerator never needs an oracle for logarithms. -/
noncomputable section
namespace Amplify.U.Grid
open Classical Finset Empirical
variable {n : ℕ}

def subset (s : Finset (Fin n)) := s.image Fin.val

def observation (t : TapeData) (h : 0 < size (weightsOf t)) (s : Finset (Fin n)) :=
  (law _ h).H ((subset s).sup (varsOf t))

theorem observation_raw (t : TapeData) (h : 0 < size (weightsOf t)) :
    observation (n:=n) t h ∈ entropyRaw (Fin n) := by
  refine ⟨Fin t.1,inferInstance,law _ h,varsOf t ∘ Fin.val,?_⟩
  funext s
  rw [observation,subset,sup_image]
  rfl

def test (s : Finset (Fin n)) (m v : ℕ) : EncodedInequality :=
  ([], List.replicate m (subset s).toList, List.replicate v (subset (univ : Finset (Fin n))).toList)

theorem test_spec (t : TapeData) (s : Finset (Fin n)) (m v : ℕ) :
    check (test s m v) t = true ↔ ∃ h : 0 < size (weightsOf t),
      m * observation t h s < (v:ℝ) * observation (n:=n) t h univ := by
  rw [check_spec]
  simp only [test,score,linval,part,List.map_replicate,List.sum_replicate,
    nsmul_eq_mul,Finset.toList_toFinset,sub_neg]
  rfl

abbrev Point (n : ℕ) := Fin (Fintype.card (Finset (Fin n))) → ℕ
abbrev Code (n : ℕ) := TapeData × ℕ × Point n

def idx (n : ℕ) := Fintype.equivFin (Finset (Fin n))
def value (b : Code n) (s : Finset (Fin n)) := b.2.2 (idx n s)
def ok (b : Code n) : Prop :=
  ∀ s : Finset (Fin n),
    (¬ check (test s (b.2.1+1) (value b s)) b.1 = true) ∧
      check (test s (b.2.1+1) (value b s + 1)) b.1 = true

theorem ok_iff (b : Code n) :
    ok b ↔ ∃ h : 0 < size (weightsOf b.1), ∀ s : Finset (Fin n),
    (value b s:ℝ) * observation (n:=n) b.1 h univ ≤ (b.2.1+1:ℝ)*observation b.1 h s ∧
    (b.2.1+1:ℝ)*observation b.1 h s < (value b s+1:ℝ)*observation (n:=n) b.1 h univ := by
  simp only [ok,test_spec,Nat.cast_add,Nat.cast_one]
  constructor
  · intro H
    obtain ⟨h,_⟩ := (H ∅).2
    refine ⟨h,fun s => ⟨le_of_not_gt (fun p => (H s).1 ⟨h,p⟩),?_⟩⟩
    exact (H s).2.choose_spec
  · rintro ⟨h,hs⟩ s
    exact ⟨fun p => not_lt.mpr (hs s).1 p.choose_spec,⟨h,(hs s).2⟩⟩

theorem value_prim (s : Finset (Fin n)) : Primrec (fun b : Code n => value b s) :=
  Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (Primrec.const _)

theorem replicate_prim (s : List ℕ) : Primrec (fun m : ℕ => List.replicate m s) := by
  have step : Primrec₂ fun (_ _ : ℕ) => s := Primrec₂.mk (Primrec.const s)
  refine (Primrec.list_map Primrec.list_range step).of_eq ?_
  intro m
  simp [List.map_const']

theorem ok_prim (n : ℕ) : PrimrecPred (ok (n:=n)) := by
  apply Select.Cert.finite_all
  intro s
  have chk (v : Code n → ℕ) (p : Primrec v) :
      PrimrecPred fun b => check (test s (b.2.1+1) (v b)) b.1 = true := by
    have q : Primrec (fun b : Code n => test s (b.2.1+1) (v b)) :=
      (Primrec.const []).pair
        (((replicate_prim _).comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair
          ((replicate_prim _).comp p))
    exact Primrec.eq.comp (check_prim.comp q Primrec.fst) (Primrec.const true)
  exact (chk _ (value_prim s)).not.and (chk _ (Primrec.succ.comp (value_prim s)))

end Amplify.U.Grid
