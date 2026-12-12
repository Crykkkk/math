import Amplify.ChainGlue
import Amplify.Machine
import Mathlib.Data.Int.Interval

/-!
A finite alternating Markov chain on absolute integer sites. Every edge carries a
copy of the original experiment. The observations at glued endpoints agree
pointwise, including on null outcomes. The extra observation at the last edge in
`Chain.segment` lets us extend one edge without any conditional entropy axioms.
-/
noncomputable section
namespace Amplify
open Classical
open ChainGlue

variable {Ω Γ Ξ : Type} [Fintype Ω]

namespace Chain

def block (U : Bool → Obs Ω) (ev : ℤ → Γ → Ω) (a b : ℤ) : Obs Γ :=
  (Finset.Icc a b).sup fun i => Obs.pull (ev i) (U (parity i))

def blockEntropy (μ : Law Ω) (U : Bool → Obs Ω) (a b : ℤ) : ℝ :=
  (∑ i ∈ Finset.Icc a b, μ.H (U (parity i))) -
    (((Finset.Icc a b).card : ℝ) - 1) * mi μ.H (U false) (U true)

end Chain

structure Chain (μ : Law Ω) (U : Bool → Obs Ω) (lo hi : ℤ) where
  Γ : Type
  [fin : Fintype Γ]
  law : Law Γ
  ev : ℤ → Γ → Ω
  marginal : ∀ i, lo ≤ i → i ≤ hi → Pres law μ (ev i)
  agree : ∀ i, lo ≤ i → i < hi → ∀ x,
    Obs.rel (U (parity (i+1))) (ev i x) (ev (i+1) x)
  segment : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → ∀ o : Obs Ω,
    law.H (Chain.block U ev a b ⊔ Obs.pull (ev b) o) =
      Chain.blockEntropy μ U a b + (μ.H (U (parity b) ⊔ o) - μ.H (U (parity b)))

attribute [instance] Chain.fin

namespace Chain
variable {μ : Law Ω} {U : Bool → Obs Ω} {lo hi : ℤ}
variable (C : Chain μ U lo hi)

def site (i : ℤ) : Obs C.Γ := Obs.pull (C.ev i) (U (parity i))

theorem H_ev (i : ℤ) (h₀ : lo ≤ i) (h₁ : i ≤ hi) (a : Obs Ω) :
    C.law.H (Obs.pull (C.ev i) a) = μ.H a :=
  (C.marginal i h₀ h₁).H a

theorem next_le (i : ℤ) (h₀ : lo ≤ i) (h₁ : i < hi) (a : Obs Ω)
    (ha : a ≤ U (parity (i+1))) :
    Obs.pull (C.ev i) a = Obs.pull (C.ev (i+1)) a := by
  have h (x : C.Γ) : Obs.rel a (C.ev i x) (C.ev (i+1) x) :=
    Obs.le_def.mp ha (C.agree i h₀ h₁ x)
  apply Obs.ext
  intro x y
  simp only [Obs.rel_pull]
  exact ⟨fun e => ChainGlue.trans (ChainGlue.trans (ChainGlue.symm (h x)) e) (h y),
    fun e => ChainGlue.trans (ChainGlue.trans (h x) e) (ChainGlue.symm (h y))⟩

theorem next (i : ℤ) (h₀ : lo ≤ i) (h₁ : i < hi) :
    Obs.pull (C.ev i) (U (parity (i+1))) = Obs.pull (C.ev (i+1)) (U (parity (i+1))) :=
  C.next_le i h₀ h₁ _ le_rfl

theorem interval (a b : ℤ) (h₀ : lo ≤ a) (h : a ≤ b) (h₁ : b ≤ hi) :
    (∑ i ∈ Finset.Icc a b, C.law.H (C.site i)) - C.law.H ((Finset.Icc a b).sup C.site) =
      (((Finset.Icc a b).card : ℝ) - 1) * mi μ.H (U false) (U true) := by
  have he := C.segment a b h₀ h h₁ ⊥
  simp only [Obs.pull_bot, sup_bot_eq, sub_self, add_zero] at he
  have hs : (∑ i ∈ Finset.Icc a b, C.law.H (C.site i)) =
      ∑ i ∈ Finset.Icc a b, μ.H (U (parity i)) := by
    apply Finset.sum_congr rfl
    intro i hi'
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi'
    exact C.H_ev i (h₀.trans ha) (hb.trans h₁) _
  change _ - C.law.H (block U C.ev a b) = _
  rw [hs,he,blockEntropy]
  ring

private theorem single [Fintype Γ] {ν : Law Γ} {ev : ℤ → Γ → Ω}
    (U : Bool → Obs Ω) (a : ℤ) (hf : Pres ν μ (ev a)) (o : Obs Ω) :
    ν.H (block U ev a a ⊔ Obs.pull (ev a) o) =
      blockEntropy μ U a a + (μ.H (U (parity a) ⊔ o) - μ.H (U (parity a))) := by
  simp only [block, blockEntropy, Finset.Icc_self, Finset.sup_singleton, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero]
  rw [← Obs.pull_sup, hf.H]
  ring

private theorem base (μ : Law Ω) (U : Bool → Obs Ω) (lo : ℤ) :
    Nonempty (Chain μ U lo lo) := by
  let ev : ℤ → Ω → Ω := fun _ => id
  have hf (i : ℤ) : Pres μ μ (ev i) := fun _ => rfl
  refine ⟨⟨Ω, μ, ev, fun i _ _ => hf i, ?_, ?_⟩⟩
  · intro i h₀ h₁
    omega
  · intro a b h₀ h h₁ o
    have e : b = a := by omega
    subst b
    exact single U a (hf a) o

private theorem step_Icc (a k : ℤ) (ha : a ≤ k) :
    Finset.Icc a (k+1) = insert (k+1) (Finset.Icc a k) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private theorem blockEntropy_step (μ : Law Ω) (U : Bool → Obs Ω)
    (a k : ℤ) (ha : a ≤ k) :
    blockEntropy μ U a (k+1) =
      blockEntropy μ U a k + (μ.H (U (parity k) ⊔ U (parity (k+1))) - μ.H (U (parity k))) := by
  have hn : k+1 ∉ Finset.Icc a k := by simp
  have e : parity (k+1) = !(parity k) := parity_offset k true
  unfold blockEntropy
  rw [step_Icc a k ha, Finset.sum_insert hn, Finset.card_insert_of_notMem hn,
    Nat.cast_add, Nat.cast_one, e]
  cases parity k <;> simp only [mi,Bool.not_false,Bool.not_true,sup_comm] <;> ring

omit [Fintype Ω] in
private theorem block_pull {U : Bool → Obs Ω} {ev : ℤ → Γ → Ω}
    {ev' : ℤ → Ξ → Ω} (f : Ξ → Γ) (a b : ℤ)
    (he : ∀ i ∈ Finset.Icc a b, ev' i = ev i ∘ f) :
    block U ev' a b = Obs.pull f (block U ev a b) := by
  unfold block
  generalize Finset.Icc a b = S at *
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have e := he i (Finset.mem_insert_self _ _)
    have es := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
    rw [Finset.sup_insert, Finset.sup_insert, Obs.pull_sup, es, e]
    rfl

include C in
private theorem extend (h : lo ≤ hi) : Nonempty (Chain μ U lo (hi+1)) := by
  let u := U (parity (hi+1))
  let f := C.ev hi
  have hf : Pres C.law μ f := C.marginal hi h le_rfl
  let ν := glue u hf
  let g := newEdge f u
  let ev : ℤ → C.Γ × Ω → Ω := fun i => if i = hi+1 then g else C.ev i ∘ Prod.fst
  have old (i : ℤ) (hi' : i ≤ hi) : ev i = C.ev i ∘ Prod.fst :=
    if_neg (show i ≠ hi+1 by omega)
  have fresh : ev (hi+1) = g := if_pos rfl
  have marginal (i : ℤ) (h₀ : lo ≤ i) (h₁ : i ≤ hi+1) : Pres ν μ (ev i) := by
    by_cases e : i = hi+1
    · rw [e, fresh]
      exact new_pres u hf
    · have ei : i ≤ hi := by omega
      rw [old i ei]
      exact (C.marginal i h₀ ei).comp (old_pres u hf)
  have past (a b : ℤ) (hb : b ≤ hi) :
      block U ev a b = Obs.pull Prod.fst (block U C.ev a b) := by
    apply block_pull
    intro i hi'
    exact old i ((Finset.mem_Icc.mp hi').2.trans hb)
  refine ⟨⟨C.Γ × Ω, ν, ev, marginal, ?_, ?_⟩⟩
  · intro i h₀ h₁ x
    by_cases e : i = hi
    · rw [e, fresh, old hi le_rfl]
      exact agrees f u x
    · rw [old i (by omega), old (i+1) (by omega)]
      exact C.agree i h₀ (by omega) x.1
  · intro a b h₀ hab h₁ o
    by_cases hb : b ≤ hi
    · rw [past a b hb, old b hb]
      change ν.H (Obs.pull Prod.fst (block U C.ev a b) ⊔
        Obs.pull Prod.fst (Obs.pull (C.ev b) o)) = _
      rw [← Obs.pull_sup, (old_pres u hf).H]
      exact C.segment a b h₀ hab hb o
    have eb : b = hi+1 := by omega
    subst b
    by_cases ea : a = hi+1
    · subst a
      exact single U (hi+1) (marginal _ h₀ le_rfl) o
    have ha : a ≤ hi := by omega
    let A := block U C.ev a hi ⊔ Obs.pull f u
    have eb' : block U ev a (hi+1) = Obs.pull Prod.fst A := by
      change (Finset.Icc a (hi+1)).sup (fun i => Obs.pull (ev i) (U (parity i))) = _
      rw [step_Icc a hi ha, Finset.sup_insert, fresh]
      change Obs.pull g u ⊔ block U ev a hi = Obs.pull Prod.fst A
      rw [past a hi le_rfl, sup_comm]
      unfold A
      rw [Obs.pull_sup, ← align f u]
      rfl
    rw [eb', fresh, joint_H u hf A le_sup_right o]
    have eA : C.law.H A =
        blockEntropy μ U a hi + (μ.H (U (parity hi) ⊔ u) - μ.H (U (parity hi))) :=
      C.segment a hi h₀ ha le_rfl u
    rw [eA, blockEntropy_step μ U a hi ha]
    unfold u
    ring

theorem exists_chain (μ : Law Ω) (U : Bool → Obs Ω) (lo hi : ℤ) (h : lo ≤ hi) :
    Nonempty (Chain μ U lo hi) := by
  have aux (n : ℕ) : Nonempty (Chain μ U lo (lo+n)) := by
    induction n with
    | zero => simpa using base μ U lo
    | succ n ih =>
      obtain ⟨C⟩ := ih
      rw [Nat.cast_succ, ← add_assoc]
      exact C.extend (by omega)
  have e : lo + ((hi-lo).toNat : ℤ) = hi := by omega
  simpa only [e] using aux (hi-lo).toNat

end Chain
end Amplify
