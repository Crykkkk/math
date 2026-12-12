import Amplify.UTGeometry
import Amplify.USyntax

/-! One common coordinate copied to a subset of the variables. These
vectors are a basis of the hyperplane where the empty coordinate vanishes.
The only inversion needed is induction over proper subsets. -/
noncomputable section
namespace Amplify.U.CommonBit
open Classical Finset
variable {K : Type}

def bit (t : Finset K) : Profile K := fun s => if Disjoint s t then 0 else 1
def bits (K : Type) : Set (Profile K) := Set.range bit

@[simp] theorem empty (t : Finset K) : bit t ∅ = 0 := by simp [bit]
theorem symm (s t : Finset K) : bit t s = bit s t := by simp only [bit,disjoint_comm]

theorem rational : ∀ y ∈ bits K, ∃ x : Finset K → ℚ, (fun j => (x j : ℝ)) = y := by
  rintro _ ⟨t,rfl⟩
  refine ⟨fun s => if Disjoint s t then 0 else 1,?_⟩
  funext s
  by_cases d : Disjoint s t <;> simp [bit,d]

def axis (t : Finset K) : Profile K := fun s => if s = t then (if t = ∅ then 0 else 1) else 0

variable [Fintype K]

theorem inversion (s : Finset K) :
    (∑ t ∈ s.powerset, axis t) = bit univ - bit sᶜ := by
  funext t
  simp only [sum_apply,axis,sum_ite_eq,mem_powerset,Pi.sub_apply,bit]
  have dc : Disjoint t sᶜ ↔ t ⊆ s := by
    simp only [disjoint_left,mem_compl,not_not,subset_iff]
  have du : Disjoint t univ ↔ t = ∅ := by
    simp [disjoint_left,eq_empty_iff_forall_notMem]
  simp only [dc,du]
  by_cases h : t = ∅
  · simp [h]
  · by_cases e : t ⊆ s <;> simp [h,e]

theorem axis_mem (s : Finset K) : axis s ∈ Submodule.span ℝ (bits K) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let V := Submodule.span ℝ (bits K)
    have h : (∑ t ∈ s.powerset, axis t) ∈ V := by
      rw [inversion]
      exact V.sub_mem (Submodule.subset_span ⟨_,rfl⟩) (Submodule.subset_span ⟨_,rfl⟩)
    have h' : (∑ t ∈ s.powerset.erase s, axis t) ∈ V := by
      apply V.sum_mem
      intro t ht
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hm,hne⟩)
    rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl s))] at h
    simpa only [add_sub_cancel_left] using V.sub_mem h h'

theorem span_iff {h : Profile K} : h ∈ Submodule.span ℝ (bits K) ↔ h ∅ = 0 := by
  constructor
  · intro e
    induction e using Submodule.span_induction with
    | mem x hx => obtain ⟨t,rfl⟩ := hx; exact empty t
    | zero => rfl
    | add _ _ _ _ hx hy => simp [hx,hy]
    | smul _ _ _ hx => simp [hx]
  · intro e
    have eq : h = ∑ s, h s • axis s := by
      funext t
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,axis,mul_ite,mul_zero,Fintype.sum_ite_eq]
      by_cases a : t = ∅ <;> simp [a,e]
    rw [eq]
    exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (axis_mem s))

abbrev NonemptySet (K : Type) := {s : Finset K // s ≠ ∅}

theorem independent (K : Type) [Fintype K] :
    LinearIndependent ℝ (fun i : NonemptySet K => bit i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have kill : ∀ v ∈ Submodule.span ℝ (bits K), (∑ t, g t * v t.val) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s,rfl⟩ := hx
      have e := congrFun h s
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
      simpa only [fun t => symm s t] using e
    | zero => simp
    | add _ _ _ _ hx hy => simp [mul_add,sum_add_distrib,hx,hy]
    | smul c _ _ hx => simp [mul_left_comm _ c,← mul_sum,hx]
  have e := kill _ (axis_mem i.val)
  rw [Fintype.sum_eq_single i] at e
  · simpa [axis,i.property] using e
  · intro t hti
    simp [axis,show t.val ≠ i.val from fun eq => hti (Subtype.ext eq)]

end Amplify.U.CommonBit
