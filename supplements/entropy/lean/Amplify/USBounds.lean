import Amplify.USFlow

/-! A finite-state bound, uniform in both the word and its depth. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Finset
variable {Q A J : Type} {d : Dev Q A J} {v : Word J}

theorem resource_sum (d : Dev Q A J) (v : Word J) (s : Finset (Stacks A)) :
    ∑ st ∈ s, (1+(st false).length+(st true).length) * resource d v st ≤ 4*2^(2*v.length) := by
  let u := (prefixes v).image d.pile
  let g := fun st : Stacks A => (1+(st false).length+(st true).length) * resource d v st
  have e : ∑ st ∈ s, g st = ∑ st ∈ s ∩ u, g st := by
    symm
    apply Finset.sum_subset (inter_subset_left)
    intro st h hn
    have hz : resource d v st = 0 := by_contra fun ne => hn (mem_inter.mpr ⟨h,occupied ne⟩)
    simp [g,hz]
  refine le_trans (e.le.trans (Finset.sum_le_sum_of_subset inter_subset_right)) ?_
  rw [show u = (prefixes v).image d.pile from rfl,sum_image d.pile_inj.injOn]
  simpa [g,resource_zero] using mass_sum v

theorem last_sum (d : Dev Q A J) (v : Word J) (s : Finset (Stacks A)) :
    ∑ st ∈ s, last d v st ≤ 2^v.length := by
  simp only [last,Finset.sum_ite_eq]
  split <;> simp

variable [Fintype J] [Fintype Q]
def budget (Q J : Type) [Fintype Q] [Fintype J] := Fintype.card (State Q J) * 36
namespace Runs
variable (r : Runs d v)
theorem single_bound (st : Stacks A) (q : State Q J) :
    r.weight q st ≤ resource d v st + ∑ a, r.work ⟨a,st⟩ := by
  cases q with
  | inl b =>
    change r.base st b ≤ _
    rcases r.small_base st b with p | ⟨a,e⟩
    · exact p.trans (Nat.le_add_right _ _)
    · rw [e]
      exact (single_le_sum (f:=fun a => r.work ⟨a,st⟩) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans
        (Nat.le_add_left _ _)
  | inr t => exact (r.partial_le t.1 t.2 st).trans (Nat.le_add_right _ _)

theorem total_bound (s : Finset (Stacks A)) (q : State Q J) :
    ∑ st ∈ s, (1+(st false).length+(st true).length) * r.weight q st ≤ 36*2^(2*v.length) := by
  apply le_trans (sum_le_sum (s:=s) (fun st _ => Nat.mul_le_mul_left
    (1+(st false).length+(st true).length) (r.single_bound st q)))
  simp only [mul_add,sum_add_distrib]
  exact (add_le_add (resource_sum d v s) (r.total s)).trans_eq (by rw [← add_mul])

theorem frame_bound : Fintype.card r.flow.routes.Index ≤ budget Q J * 2^(2*v.length) := by
  rw [r.flow.frame]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (sum_le_sum (fun q _ => r.total_bound r.flow.support q)).trans_eq ?_
  simp [budget,mul_assoc]

omit [Fintype J] [Fintype Q] in
theorem error_bound (s : Finset (Stacks A)) : ∑ st ∈ s, r.error st ≤ 3*2^v.length := by
  simp only [error,sum_add_distrib]
  have p := last_sum d v s
  have q := r.errors s
  omega

variable [Fintype A]
theorem lost_bound : r.flow.routes.lost ≤
    (Fintype.card (Instr Q A J) * 3) * 2^v.length := by
  refine r.flow.lost_le.trans ((sum_le_sum (fun _ _ => r.error_bound r.flow.support)).trans_eq ?_)
  simp [mul_assoc]

end Runs
end Amplify.U.Stream
