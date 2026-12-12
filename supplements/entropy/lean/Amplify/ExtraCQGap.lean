import Amplify.ExtraCQSeed
import Amplify.Database

/-! A concrete finite set database on which the number of satisfying
assignments of the first query is exactly eight times that of the second. -/
noncomputable section
namespace Amplify
open Classical

def ExactBad (F : EncodedInequality) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : AddCommGroup Ω) (v : ℕ → Obs Ω),
    score (Law.uniform Ω) v (F.2.1.map List.toFinset) (F.2.2.map List.toFinset) =
      -(3 * Real.log 2) ∧
    ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y

theorem Raw.code_exact {α : Type} [Primcodable α] {Q : α → Type} {A : Type}
    [∀ x, Fintype (Q x)] [Fintype A] {M : ∀ x, Machine (Q x) A}
    (p : MachinePresentation M) (x : α) (h : (M x).Stops) : ExactBad (code p x) := by
  obtain ⟨Ω,f,g,t,ok,exactSeed,stable⟩ := Model.halting_exact h
  obtain ⟨v,hv,hr⟩ := extend_stable p x t stable
  change unpack p x v = t at hv
  refine ⟨Ω,f,g,v,?_,hr⟩
  rw [← hv] at ok exactSeed
  rw [code_score, Compiler.total_zero (Law.uniform Ω).shannon ((tests_spec p x).mpr ok),
    mul_zero, zero_sub, exactSeed]

theorem exact_compiler :
    ∃ f : Nat.Partrec.Code → EncodedInequality, Primrec f ∧ ∀ c, (f c).WellFormed ∧
      (Nonhalting c → (f c).Valid) ∧ ((c.eval 0).Dom → ExactBad (f c)) := by
  obtain ⟨L,fin,inh,P,hP⟩ := RecBridge.universal
  let p := postPresentation P
  exact ⟨fun c => Raw.code p (RecBridge.codeword c),
    (Raw.code_prim p).comp RecBridge.codeword_primrec,
    fun c => ⟨Raw.code_wellFormed p _,fun h => Raw.code_valid p _ (fun d => h ((hP c).mp d)),
      fun h => Raw.code_exact p _ ((hP c).mpr h)⟩⟩

namespace CQ.Code

def Gap8 (w : Instance) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (d : Data D),
    IsSet d ∧ 0 < eval d w.2 ∧ eval d w.1 = 8 * eval d w.2

theorem Gap8.not_set {w : Instance} (hg : Gap8 w) : ¬ SetLe w := by
  obtain ⟨D,fin,ne,d,hs,hp,he⟩ := hg
  intro h
  have ht := h d hs
  omega

theorem eight_of_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log b = Real.log a + -(3 * Real.log 2)) : a = 8 * b := by
  have hp : 0 < ((8*b : ℕ) : ℝ) := by positivity
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    convert Real.log_pow 2 3 using 1
    norm_num
  have he : Real.log a = Real.log ((8*b : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (by norm_num) (Nat.cast_pos.mpr hb).ne']
    norm_num only [Nat.cast_ofNat]
    rw [h8,h]
    ring
  exact Nat.cast_injective (R := ℝ) (le_antisymm
    ((Real.log_le_log_iff (Nat.cast_pos.mpr ha) hp).mp he.le)
    ((Real.log_le_log_iff hp (Nat.cast_pos.mpr ha)).mp he.ge))

theorem gap_of_exact (F : EncodedInequality) (h : F.WellFormed) (hb : ExactBad F) :
    Gap8 (compile F) := by
  obtain ⟨X,fin,grp,u,hs,hst⟩ := hb
  let v := fun i : Idx F.1 => u i.val
  have he : score (Law.uniform X) v (pos F) (neg F) = -(3 * Real.log 2) := by
    rw [show v = (fun i : Idx F.1 => u i.val) from rfl, score_select F h]
    exact hs
  obtain ⟨ha,hb,hl⟩ := image_gap v (fun i => hst i.val) (pos F) (neg F)
  rw [he] at hl
  refine ⟨X → Prop,inferInstance,inferInstance,encodeDB (imageDB v),
    encode_isSet (isSet_image v),?_⟩
  rw [eval_left F h,eval_right F h,decode_encode]
  exact ⟨hb,eight_of_log ha hb hl⟩

theorem gap_reduction :
    ∃ f : Nat.Partrec.Code → Instance, Primrec f ∧ ∀ c, Legal (f c) ∧
      (Nonhalting c → BagLe (f c)) ∧ ((c.eval 0).Dom → Gap8 (f c)) := by
  obtain ⟨f,p,h⟩ := exact_compiler
  exact ⟨_,compile_primrec.comp p,fun c => ⟨compile_legal _ (h c).1,
    fun n => bag_of_valid _ (h c).1 ((h c).2.1 n),
    fun d => gap_of_exact _ (h c).1 ((h c).2.2 d)⟩⟩

end CQ.Code
end Amplify
