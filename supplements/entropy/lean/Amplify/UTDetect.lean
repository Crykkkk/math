import Amplify.UTEnumerate
import Amplify.UTBoxes

/-! A closed query box misses a prefix body iff it already misses
one finite surviving level. Only finitely many halting times then matter. -/
noncomputable section
namespace Amplify.U.Stream.BoxTest
open Classical Select.Cert
open Nat.Partrec (Code)
variable {J : Type} [Fintype J] [Primcodable (J → Bool)]
abbrev Seq (J : Type) := List (J → Bool)

def ban (i : ℕ) (v : Seq J) := ((program i).eval (serial v)).Dom
def blocked (i t : ℕ) (v : Seq J) :=
  ∃ u ∈ initial v, Code.evaln t (program i) (serial u) ≠ none
def test (i : ℕ) (w : Seq J) (n t : ℕ) :=
  ∀ v ∈ level (J → Bool) n, ¬overlaps w v ∨ blocked i t v

variable {i t s : ℕ} {w v : Seq J}

omit [Fintype J] in
theorem blocked.mono (h : blocked i t v) (le : t ≤ s) : blocked i s v := by
  obtain ⟨u,e,k⟩ := h
  refine ⟨u,e,?_⟩
  cases z : Code.evaln t (program i) (serial u) with
  | none => exact False.elim (k z)
  | some y =>
    rw [Option.mem_def.mp (Code.evaln_mono le (Option.mem_def.mpr z))]
    simp

omit [Fintype J] in
theorem blocked_iff : (∃ t, blocked i t v) ↔ ¬ Good (ban i) v := by
  constructor
  · rintro ⟨t,u,p,h⟩ g
    apply g u (mem_initial.mp p)
    cases z : Code.evaln t (program i) (serial u) with
    | none => exact False.elim (h z)
    | some y => exact Part.dom_iff_mem.mpr ⟨y,Code.evaln_sound z⟩
  · intro h
    unfold Good at h
    push Not at h
    obtain ⟨u,p,z⟩ := h
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp z
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp hy
    exact ⟨t,u,mem_initial.mpr p,by rw [Option.mem_def.mp ht]; simp⟩

omit [Primcodable (J → Bool)] in
theorem missed_level {D : Seq J → Prop} (h : Disjoint (cube w) (Body D)) :
    ∃ n, Disjoint (cube w) (layer D n) := by
  by_contra! e
  let P := fun n => cube w ∩ layer D n
  have desc : ∀ n, P (n+1) ⊆ P n := by
    rintro n x ⟨hw,v,len,g,hv⟩
    exact ⟨hw,layer_of_longer g hv (by omega)⟩
  have pos : ∀ n, (P n).Nonempty := fun n => Set.not_disjoint_iff_nonempty_inter.mp (e n)
  have closed : ∀ n, IsClosed (P n) :=
    fun n => (cube_closed w).inter (layer_closed D n)
  have cp : IsCompact (P 0) := (cube_compact w).of_isClosed_subset (closed 0) Set.inter_subset_left
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    P desc pos cp closed
  exact Set.disjoint_left.mp h (Set.mem_iInter.mp hy 0).1 (fun n => (Set.mem_iInter.mp hy n).2)

omit [Fintype J] in
theorem common_time (L : List (Seq J)) (h : ∀ v ∈ L, overlaps w v → ¬Good (ban i) v) :
    ∃ t, ∀ v ∈ L, ¬overlaps w v ∨ blocked i t v := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons v L ih =>
    obtain ⟨t,ht⟩ := ih (fun u p => h u (by simp [p]))
    obtain ⟨s,hs⟩ : ∃ s, ¬overlaps w v ∨ blocked i s v := by
      by_cases e : overlaps w v
      · obtain ⟨s,f⟩ := blocked_iff.mpr (h v (by simp) e)
        exact ⟨s,.inr f⟩
      · exact ⟨0,.inl e⟩
    refine ⟨max s t,?_⟩
    intro u p
    rcases List.mem_cons.mp p with rfl|p
    · exact hs.imp_right fun e => e.mono (le_max_left _ _)
    · exact (ht _ p).imp_right fun e => e.mono (le_max_right _ _)

theorem disjoint_iff :
    Disjoint (cube w) (Body (ban i)) ↔ ∃ n t, test i w n t := by
  constructor
  · intro h
    obtain ⟨n,d⟩ := missed_level h
    refine ⟨n,common_time _ ?_⟩
    intro v hv o g
    obtain ⟨x,p,q⟩ := Set.not_disjoint_iff.mp ((overlaps_iff w v).mp o)
    exact Set.disjoint_left.mp d p ⟨v,mem_level.mp hv,g,q⟩
  · rintro ⟨n,t,h⟩
    apply Set.disjoint_left.mpr
    intro x hx b
    obtain ⟨v,l,g,p⟩ := b n
    have o : overlaps w v := (overlaps_iff w v).mpr (Set.not_disjoint_iff.mpr ⟨x,hx,p⟩)
    exact blocked_iff.mp ⟨t,(h _ (mem_level.mpr l)).resolve_left (not_not.mpr o)⟩ g

end Amplify.U.Stream.BoxTest
