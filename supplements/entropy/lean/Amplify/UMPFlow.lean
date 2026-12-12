import Amplify.UMPRouting

/-! Readouts and frame budgets for the finite partial model. Support can be enlarged without increasing the frame count. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}

namespace PartialFlow
variable (f : PartialFlow T)

variable [Fintype Q]

theorem count (q : Q) (emptyLeft : ∀ st, f.weight q st ≠ 0 → st false = []) :
    f.routes.count q = f.weight q (fun _ => []) := by
  let W := {v : f.routes.V // (f.routes.loc v).q = q ∧ (f.routes.loc v).stack true = []}
  let a : Fin (f.weight q (fun _ => [])) → W := fun i => ⟨⟨fun _ => [],q,i⟩,rfl,rfl⟩
  have eq : Function.Bijective a := by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      change (⟨fun _ => [],q,i⟩ : f.V) = ⟨fun _ => [],q,j⟩ at h'
      have e : (⟨q,i⟩ : (s : Q) × Fin (f.weight s (fun _ => []))) = ⟨q,j⟩ :=
        eq_of_heq (Sigma.mk.inj h').2
      exact eq_of_heq (Sigma.mk.inj e).2
    · rintro ⟨⟨st,u,i⟩,hu,ht⟩
      change u = q at hu
      change st true = [] at ht
      subst u
      have e : st = fun _ => [] := funext fun b => by
        cases b
        · exact emptyLeft _ (Nat.ne_of_gt (Fin.pos i))
        · exact ht
      subst st
      exact ⟨i,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective a eq)).symm.trans (Fintype.card_fin _)


theorem frame :
    Fintype.card f.routes.Index =
      ∑ st ∈ f.support, (1 + (st false).length + (st true).length) * ∑ q, f.weight q st := by
  let e : f.Values ≃ f.routes.V := f.values_equiv
  let b (st : Stacks A) := 1 + (st false).length + (st true).length
  have h : (∑ v : f.Values, b v.1.val) = ∑ u : f.routes.V, f.routes.weight u :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [f.routes.card_index,← h]
  rw [← Finset.sum_attach f.support (fun st => b st * ∑ q, f.weight q st)]
  simp only [Values,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_sigma,Fintype.card_fin,
    smul_eq_mul]
  apply sum_congr rfl
  intro s _
  exact Nat.mul_comm _ _

omit [Fintype Q] in
theorem support_le {S : Finset (Stacks A)}
    (h : ∀ st q, f.weight q st ≠ 0 → st ∈ S) : f.support ⊆ S := by
  intro st ht
  obtain ⟨q,hq⟩ := f.mem_support.mp ht
  exact h st q hq

theorem frame_of_subset {S : Finset (Stacks A)} (hs : f.support ⊆ S) :
    Fintype.card f.routes.Index =
      ∑ st ∈ S, (1 + (st false).length + (st true).length) * ∑ q, f.weight q st := by
  rw [f.frame]
  apply sum_subset hs
  intro st _ h
  have he : ∀ q, f.weight q st = 0 := by
    intro q
    by_contra hn
    exact h (f.mem_support.mpr ⟨q,hn⟩)
  simp [he]

theorem lost_le_of_subset [Fintype I] {S : Finset (Stacks A)} (hs : f.support ⊆ S) :
    f.routes.lost ≤ ∑ i, ∑ st ∈ S, f.error i st :=
  f.lost_le.trans (sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))

end PartialFlow
end Amplify.U

