import Amplify.RankBase

/-! A finite chain of subspace arrangements, by iterated gluing. -/
noncomputable section
namespace Amplify.Rank
open Classical
variable {K Ω Γ Ξ : Type} [Field K] [AddCommGroup Ω] [Module K Ω] [FiniteDimensional K Ω]
  [AddCommGroup Γ] [Module K Γ] [FiniteDimensional K Γ] [AddCommGroup Ξ] [Module K Ξ]
namespace Chain

def block (U : Bool → (Submodule K Ω)) (ev : ℤ → Ω →ₗ[K] Γ) (a b : ℤ) : (Submodule K Γ) :=
  (Finset.Icc a b).sup fun i => pull (ev i) (U (parity i))

def blockEntropy (U : Bool → (Submodule K Ω)) (a b : ℤ) : ℝ :=
  (∑ i ∈ Finset.Icc a b, H (U (parity i))) -
    (((Finset.Icc a b).card : ℝ) - 1) * mi H (U false) (U true)

end Chain

structure Chain (U : Bool → (Submodule K Ω)) (lo hi : ℤ) where
  Γ : Type
  [grp : AddCommGroup Γ]
  [mod : Module K Γ]
  [fin : FiniteDimensional K Γ]
  ev : ℤ → Ω →ₗ[K] Γ
  marginal : ∀ i, lo ≤ i → i ≤ hi → Function.Injective (ev i)
  agree : ∀ i, lo ≤ i → i < hi → ∀ a ≤ U (parity (i+1)), pull (ev i) a = pull (ev (i+1)) a
  segment : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → ∀ o : (Submodule K Ω),
    H (Chain.block U ev a b ⊔ pull (ev b) o) =
      Chain.blockEntropy U a b + (H (U (parity b) ⊔ o) - H (U (parity b)))

attribute [instance] Chain.grp Chain.mod Chain.fin

namespace Chain
variable {U : Bool → (Submodule K Ω)} {lo hi : ℤ}
variable (C : Chain U lo hi)

def site (i : ℤ) : Submodule K C.Γ := pull (C.ev i) (U (parity i))

omit [FiniteDimensional K Ω] in
theorem H_ev (i : ℤ) (h₀ : lo ≤ i) (h₁ : i ≤ hi) (a : (Submodule K Ω)) :
    H (pull (C.ev i) a) = H a :=
  preserve (C.marginal i h₀ h₁) a

omit [FiniteDimensional K Ω] in
theorem next_le (i : ℤ) (h₀ : lo ≤ i) (h₁ : i < hi) (a : (Submodule K Ω))
    (ha : a ≤ U (parity (i+1))) :
    pull (C.ev i) a = pull (C.ev (i+1)) a := C.agree i h₀ h₁ a ha

omit [FiniteDimensional K Ω] in
theorem next (i : ℤ) (h₀ : lo ≤ i) (h₁ : i < hi) :
    pull (C.ev i) (U (parity (i+1))) = pull (C.ev (i+1)) (U (parity (i+1))) :=
  C.next_le i h₀ h₁ _ le_rfl

omit [FiniteDimensional K Ω] in
theorem interval (a b : ℤ) (h₀ : lo ≤ a) (h : a ≤ b) (h₁ : b ≤ hi) :
    (∑ i ∈ Finset.Icc a b, H (C.site i)) - H ((Finset.Icc a b).sup C.site) =
      (((Finset.Icc a b).card : ℝ) - 1) * mi H (U false) (U true) := by
  have he := C.segment a b h₀ h h₁ ⊥
  simp only [pull_bot, sup_bot_eq, sub_self, add_zero] at he
  have hs : (∑ i ∈ Finset.Icc a b, H (C.site i)) =
      ∑ i ∈ Finset.Icc a b, H (U (parity i)) := by
    apply Finset.sum_congr rfl
    intro i hi'
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi'
    exact C.H_ev i (h₀.trans ha) (hb.trans h₁) _
  change _ - H (block U C.ev a b) = _
  rw [hs,he,blockEntropy]
  ring

omit [FiniteDimensional K Ω] [FiniteDimensional K Γ] in
private theorem single {ev : ℤ → Ω →ₗ[K] Γ}
    (U : Bool → (Submodule K Ω)) (a : ℤ) (hf : Function.Injective (ev a)) (o : (Submodule K Ω)) :
    H (block U ev a a ⊔ pull (ev a) o) =
      blockEntropy U a a + (H (U (parity a) ⊔ o) - H (U (parity a))) := by
  simp only [block, blockEntropy, Finset.Icc_self, Finset.sup_singleton, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero]
  rw [← pull_sup, preserve hf]
  ring

private theorem base (U : Bool → (Submodule K Ω)) (lo : ℤ) :
    Nonempty (Chain U lo lo) := by
  let ev : ℤ → Ω →ₗ[K] Ω := fun _ => LinearMap.id
  have hf (i : ℤ) : Function.Injective (ev i) := Function.injective_id
  refine ⟨⟨Ω, ev, fun i _ _ => hf i, ?_, ?_⟩⟩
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

omit [FiniteDimensional K Ω] in
private theorem blockEntropy_step (U : Bool → (Submodule K Ω))
    (a k : ℤ) (ha : a ≤ k) :
    blockEntropy U a (k+1) =
      blockEntropy U a k + (H (U (parity k) ⊔ U (parity (k+1))) - H (U (parity k))) := by
  have hn : k+1 ∉ Finset.Icc a k := by simp
  have e : parity (k+1) = !(parity k) := parity_offset k true
  unfold blockEntropy
  rw [step_Icc a k ha, Finset.sum_insert hn, Finset.card_insert_of_notMem hn,
    Nat.cast_add, Nat.cast_one, e]
  cases parity k <;> simp only [mi,Bool.not_false,Bool.not_true,sup_comm] <;> ring


omit [FiniteDimensional K Ω] [FiniteDimensional K Γ] in
private theorem block_pull {U : Bool → (Submodule K Ω)} {ev : ℤ → Ω →ₗ[K] Γ}
    {ev' : ℤ → Ω →ₗ[K] Ξ} (f : Γ →ₗ[K] Ξ) (a b : ℤ)
    (he : ∀ i ∈ Finset.Icc a b, ev' i = f.comp (ev i)) :
    block U ev' a b = pull f (block U ev a b) := by
  unfold block
  generalize Finset.Icc a b = S at *
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have e := he i (Finset.mem_insert_self _ _)
    have es := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
    rw [Finset.sup_insert, Finset.sup_insert, pull_sup, es, e]
    exact congrArg (fun a => a ⊔ pull f (S.sup fun j => pull (ev j) (U (parity j)))) (Submodule.map_comp _ _ _)

include C in
private theorem extend (h : lo ≤ hi) : Nonempty (Chain U lo (hi+1)) := by
  let u := U (parity (hi+1))
  let f := C.ev hi
  have hf : Function.Injective f := C.marginal hi h le_rfl
  let j := old (W:=C.Γ) u
  let g := fresh u f
  let ev : ℤ → Ω →ₗ[K] C.Γ × (Ω ⧸ u) := fun i =>
    if i = hi+1 then g else j.comp (C.ev i)
  have past_ev (i : ℤ) (hi' : i ≤ hi) : ev i = j.comp (C.ev i) :=
    if_neg (show i ≠ hi+1 by omega)
  have last : ev (hi+1) = g := if_pos rfl
  have marginal (i : ℤ) (h₀ : lo ≤ i) (h₁ : i ≤ hi+1) : Function.Injective (ev i) := by
    by_cases e : i = hi+1
    · rw [e, last]
      exact fresh_inj u f hf
    · rw [past_ev i (by omega)]
      exact (old_inj (W:=C.Γ) u).comp (C.marginal i h₀ (by omega))
  have past (a b : ℤ) (hb : b ≤ hi) :
      block U ev a b = pull j (block U C.ev a b) := by
    apply block_pull
    intro i hi'
    exact past_ev i ((Finset.mem_Icc.mp hi').2.trans hb)
  refine ⟨⟨C.Γ × (Ω ⧸ u), ev, marginal, ?_, ?_⟩⟩
  · intro i h₀ h₁ x hx
    by_cases e : i = hi
    · subst i
      rw [last, past_ev hi le_rfl, match_sub u f hx]
      exact Submodule.map_comp _ _ _
    · rw [past_ev i (by omega), past_ev (i+1) (by omega)]
      unfold pull
      rw [Submodule.map_comp,Submodule.map_comp]
      exact congrArg (pull j) (C.agree i h₀ (by omega) x hx)
  · intro a b h₀ hab h₁ o
    by_cases hb : b ≤ hi
    · rw [past a b hb, past_ev b hb, show pull (j.comp (C.ev b)) o =
        pull j (pull (C.ev b) o) from Submodule.map_comp _ _ _]
      rw [← pull_sup, preserve (old_inj (W:=C.Γ) u)]
      exact C.segment a b h₀ hab hb o
    have eb : b = hi+1 := by omega
    subst b
    by_cases ea : a = hi+1
    · subst a
      exact single U (hi+1) (marginal _ h₀ le_rfl) o
    have ha : a ≤ hi := by omega
    let A := block U C.ev a hi ⊔ pull f u
    have eb' : block U ev a (hi+1) = pull j A := by
      change (Finset.Icc a (hi+1)).sup (fun i => pull (ev i) (U (parity i))) = _
      rw [step_Icc a hi ha, Finset.sup_insert, last]
      change pull g u ⊔ block U ev a hi = pull j A
      rw [past a hi le_rfl, sup_comm]
      unfold A
      rw [pull_sup]
      exact congrArg _ (match_sub u f le_rfl)
    rw [eb', last, joint u f hf A le_sup_right o]
    have eA : H A =
        blockEntropy U a hi + (H (U (parity hi) ⊔ u) - H (U (parity hi))) :=
      C.segment a hi h₀ ha le_rfl u
    rw [eA, blockEntropy_step U a hi ha]


theorem exists_chain (U : Bool → (Submodule K Ω)) (lo hi : ℤ) (h : lo ≤ hi) :
    Nonempty (Chain U lo hi) := by
  have aux (n : ℕ) : Nonempty (Chain U lo (lo+n)) := by
    induction n with
    | zero => simpa using base U lo
    | succ n ih =>
      obtain ⟨C⟩ := ih
      rw [Nat.cast_succ, ← add_assoc]
      exact C.extend (by omega)
  have e : lo + ((hi-lo).toNat : ℤ) = hi := by omega
  simpa only [e] using aux (hi-lo).toNat

end Chain
end Amplify.Rank

