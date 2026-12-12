import Amplify.CQCodeBase
import Amplify.CQSyntax

/-!
A label list may contain repetitions. The type of distinct labels is its
membership subtype, and the list order determines tuple positions. Every
typed coordinate occurs in the order, so the tuple encoding is injective.
-/
namespace Amplify.CQ.Code

abbrev Idx (xs : List ℕ) := {i : ℕ // i ∈ xs}

def select (xs s : List ℕ) : Finset (Idx xs) :=
  Finset.univ.filter (fun i => i.val ∈ s)

@[simp] theorem mem_select {xs s : List ℕ} {i : Idx xs} :
    i ∈ select xs s ↔ i.val ∈ s := by simp [select]

variable {xs : List ℕ}

def order (S : Finset (Idx xs)) : List S :=
  (xs.attach.filter (fun i => decide (i ∈ S))).attach.map
    (fun i => ⟨i.val, by
      have h := (List.mem_filter.mp i.property).2
      exact of_decide_eq_true h⟩)

theorem mem_order (S : Finset (Idx xs)) (i : S) : i ∈ order S := by
  have he : i.val ∈ xs.attach.filter (fun j => decide (j ∈ S)) :=
    List.mem_filter.mpr ⟨List.mem_attach _ _, decide_eq_true i.property⟩
  unfold order
  apply List.mem_map.mpr
  exact ⟨⟨i.val,he⟩,List.mem_attach _ _,rfl⟩

def positions (S : Finset (Idx xs)) := (order S).map fun i => i.val.val

theorem mem_positions {S : Finset (Idx xs)} (i : Idx xs) :
    i.val ∈ positions S ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, _, he⟩ := List.mem_map.mp h
    exact (Subtype.ext he : j.val = i) ▸ j.property
  · intro h
    exact List.mem_map.mpr ⟨⟨i,h⟩,mem_order _ _,rfl⟩

theorem positions_injective : Function.Injective (@positions xs) := by
  intro S T he
  ext i
  rw [← mem_positions i, ← mem_positions i, he]

theorem relName_injective : Function.Injective relName :=
  fun _ _ h => Encodable.encode_injective (Nat.succ.inj h)

theorem full_positions (xs : List ℕ) :
    xs.attach.map Subtype.val = xs := by
  simp

theorem positions_select (xs s : List ℕ) :
    positions (select xs s) = mask xs s := by
  unfold positions order
  rw [List.map_map]
  change (xs.attach.filter (fun i => decide (i ∈ select xs s))).attach.map
    (fun j => Subtype.val j.val) = _
  rw [List.attach_map_val]
  have hf := List.filter_map (l := xs.attach) (f := Subtype.val)
    (p := fun i => decide (i ∈ s))
  rw [full_positions] at hf
  simpa [mask,Function.comp_def] using hf.symm

theorem select_nonempty (s : List ℕ) (hs : s ≠ []) (hi : ∀ i ∈ s, i ∈ xs) :
    (select xs s).Nonempty := by
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ hs
  exact ⟨⟨i,hi i h⟩,mem_select.mpr h⟩

theorem select_sup {L : Type} [SemilatticeSup L] [OrderBot L] (v : ℕ → L) (s : List ℕ)
    (hi : ∀ i ∈ s, i ∈ xs) :
    (select xs s).sup (fun i => v i.val) = s.toFinset.sup v := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i h
    exact Finset.le_sup (List.mem_toFinset.mpr (mem_select.mp h))
  · apply Finset.sup_le
    intro i h
    have hm := List.mem_toFinset.mp h
    exact Finset.le_sup (s := select xs s) (f := fun j : Idx xs => v j.val)
      (b := ⟨i,hi i hm⟩) (mem_select.mpr hm)

def pos (F : EncodedInequality) := F.2.1.map (select F.1)
def neg (F : EncodedInequality) := F.2.2.map (select F.1)

theorem idx_nonempty (F : EncodedInequality) (h : F.WellFormed) : Nonempty (Idx F.1) := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h.names_nonempty
  exact ⟨⟨i,hi⟩⟩

theorem pos_nonempty (F : EncodedInequality) (h : F.WellFormed) :
    ∀ S ∈ pos F, S.Nonempty := by
  intro S hs
  obtain ⟨s,hp,rfl⟩ := List.mem_map.mp hs
  exact select_nonempty s (h.pos s hp).1 (h.pos s hp).2

theorem score_select {Ω : Type} [Fintype Ω] (F : EncodedInequality) (h : F.WellFormed)
    (μ : Law Ω) (v : ℕ → Obs Ω) :
    score μ (fun i : Idx F.1 => v i.val) (pos F) (neg F) =
      score μ v (F.2.1.map List.toFinset) (F.2.2.map List.toFinset) := by
  have hl (P : List (List ℕ)) (hp : ∀ s ∈ P, s ≠ [] ∧ ∀ i ∈ s, i ∈ F.1) :
      part μ.H (fun i : Idx F.1 => v i.val) (P.map (select F.1)) =
        part μ.H v (P.map List.toFinset) := by
    unfold part
    rw [List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s hs
    exact congrArg μ.H (select_sup v s (hp s hs).2)
  unfold score linval pos neg
  rw [hl _ h.pos,hl _ h.neg]

theorem valid_select (F : EncodedInequality) (h : F.WellFormed) (hv : F.Valid)
    {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : Idx F.1 → Obs Ω) :
    0 ≤ score μ v (pos F) (neg F) := by
  let f (i : ℕ) : Obs Ω := if hi : i ∈ F.1 then v ⟨i,hi⟩ else ⊥
  have he : (fun i : Idx F.1 => f i.val) = v := by
    funext i
    simp [f, i.property]
  have hh := hv μ f
  rw [← score_select F h, he] at hh
  exact hh

end Amplify.CQ.Code
