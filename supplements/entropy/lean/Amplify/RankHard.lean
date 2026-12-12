import Amplify.RankModel
import Amplify.RankUnfold
import Amplify.Undecidable

/-! One primitive-recursive reduction that works over every field, using
the actual dimension of the sum of subspaces for each named set. -/
noncomputable section
namespace Amplify.Rank
open Raw
variable {K : Type} [Field K]
private theorem rowPlus_read (t : Row) :
    (rowPlus t).map List.toFinset = Compiler.positive (readRow t) := by
  rcases t with ⟨a,b,x,y,z⟩
  cases a <;> cases b <;>
    simp [rowPlus,readRow,Compiler.positive,List.toFinset_append]
  ext i
  simp

private theorem rowMinus_read (t : Row) :
    (rowMinus t).map List.toFinset = Compiler.negative (readRow t) := by
  rcases t with ⟨a,b,x,y,z⟩
  cases a <;> cases b <;>
    simp [rowMinus,readRow,Compiler.negative,List.toFinset_append] <;> ext i <;> simp

variable {Ω : Type} [AddCommGroup Ω] [Module K Ω] [FiniteDimensional K Ω] (v : ℕ → Submodule K Ω)

private theorem strip_part (l : List (List ℕ)) :
    part H v ((stripEmpty l).map List.toFinset) = part H v (l.map List.toFinset) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    by_cases h : s = []
    · subst s
      simpa [part,stripEmpty,shannon.empty] using ih
    · rw [show stripEmpty (s::l) = s :: stripEmpty l from
        List.filter_cons_of_pos (decide_eq_true h)]
      simpa [part] using congrArg (fun z => H (s.toFinset.sup v) + z) ih

private theorem generic_score (n : ℕ) (l r : Rows) :
    linval H v
      ((stripEmpty (scaledTerms n (l.flatMap rowPlus) (r.flatMap rowMinus))).map List.toFinset)
      ((stripEmpty (scaledTerms n (l.flatMap rowMinus) (r.flatMap rowPlus))).map List.toFinset) =
      (n:ℝ) * Compiler.total H v (l.map readRow) - Compiler.total H v (r.map readRow) := by
  unfold linval
  rw [strip_part,strip_part,← Compiler.expand_sub]
  simp only [scaledTerms,Compiler.repeatTerms,linval,List.map_append,List.map_flatten,
    List.map_replicate,List.map_flatMap,List.flatMap_map,rowPlus_read,rowMinus_read]

theorem output_score (l r : Rows) :
    linval H v ((output l r).2.1.map List.toFinset) ((output l r).2.2.map List.toFinset) =
      288 * Compiler.total H v (l.map readRow) - Compiler.total H v (r.map readRow) := by
  simpa only [Nat.cast_ofNat] using generic_score v 288 l r


variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

def Valid (K : Type) [Field K] (F : EncodedInequality) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (v : ℕ → Submodule K V),
    0 ≤ linval H v (F.2.1.map List.toFinset) (F.2.2.map List.toFinset)

theorem code_value :
    linval H v ((code p x).2.1.map List.toFinset) ((code p x).2.2.map List.toFinset) =
      288 * Compiler.total H v ((tests p x).map readRow) - seed (M x) (unpack p x v) H := by
  rw [code,output_score,initial_spec]

variable [∀ x, Fintype (Q x)] [Fintype A]

theorem valid_iff : Valid K (code p x) ↔ ¬ (M x).Stops := by
  constructor
  · rintro h ⟨N,done⟩
    let τ := Tree.tape K (M x) N
    let t := Tree.model τ (M x)
    letI : Nonempty (Label (Q x) A) := ⟨(false,.inl (.frame 0))⟩
    let w := t ∘ Function.invFun (encodeLabel p x)
    have hw : unpack p x w = t := by
      funext i
      exact congrArg t (Function.leftInverse_invFun (encodeLabel_injective p x) i)
    have good : Good (M x) (unpack p x w) H 0 := hw.symm ▸ Tree.good done
    have eq := h w
    rw [code_value,Compiler.total_zero shannon ((tests_spec p x).mpr good),
      mul_zero, zero_sub,hw] at eq
    exact (neg_neg_of_pos (Tree.initial_pos K (M x) N)).not_ge eq
  · intro d V g m fin w
    rw [code_value]
    exact sub_nonneg.mpr (nonhalting_bound d (Compiler.total_nonneg shannon w _)
      ((tests_spec p x).mp (Compiler.covered_total shannon w _)))

theorem effective_reduction :
    ∃ f : Nat.Partrec.Code → EncodedInequality, Primrec f ∧ ∀ c,
      (f c).WellFormed ∧ ∀ (k : Type) [Field k], Valid k (f c) ↔ Nonhalting c := by
  obtain ⟨L,fin,inh,P,hP⟩ := RecBridge.universal
  refine ⟨_, (Raw.code_prim (postPresentation P)).comp RecBridge.codeword_primrec,
    fun c => ⟨Raw.code_wellFormed _ _, ?_⟩⟩
  intro k inst
  exact (valid_iff _ _).trans (not_congr (hP c))

theorem hard (k : Type) [Field k] : CoREHard (Valid k) := by
  obtain ⟨f,hf,h⟩ := effective_reduction
  exact ReductionCertificate.hardness hf fun c => (h c).2 k

theorem undecidable (k : Type) [Field k] : ¬ ComputablePred (Valid k) :=
  CoREHard.undecidable (P:=Valid k) (hard k)

theorem all_fields_hard : CoREHard (fun F => ∀ (k : Type) [Field k], Valid k F) := by
  obtain ⟨f,hf,h⟩ := effective_reduction
  refine ReductionCertificate.hardness (P:=fun F => ∀ (k : Type) [Field k], Valid k F) hf (fun c => ⟨fun d => ?_, fun n k inst => ?_⟩)
  · exact ((h c).2 ℚ).mp (d ℚ)
  · exact ((h c).2 k).mpr n

end Amplify.Rank
