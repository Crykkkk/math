import Amplify.ExtraCQTree

/-! Closed hardness on connected, alpha-acyclic queries and the
schema-preservation step for any fixed list of entropy names. -/
namespace Amplify.CQ.Code
open Classical

def Restricted (w : Instance) : Prop :=
  Legal w ∧ Common w.1 ∧ Common w.2 ∧ JoinTree w.1 ∧ JoinTree w.2

def connectedCompile (F : EncodedInequality) := connect (compile F)

theorem connectedCompile_primrec : Primrec connectedCompile := connect_primrec.comp compile_primrec

theorem connectedCompile_shape (F : EncodedInequality) (h : F.WellFormed) :
    Restricted (connectedCompile F) :=
  ⟨connect_legal (compile_legal _ h),cone_common (compile_nonempty F).1,
    cone_common (compile_nonempty F).2,(compile_trees F).1.coned,(compile_trees F).2.coned⟩

theorem connectedCompile_valid (F : EncodedInequality) (h : F.WellFormed) (hv : F.Valid) :
    BagLe (connectedCompile F) :=
  connect_bag (compile_nonempty F).1 (compile_nonempty F).2 (bag_of_valid F h hv)

theorem connectedCompile_exact (F : EncodedInequality) (h : F.WellFormed) (hb : ExactBad F) :
    Gap8 (connectedCompile F) :=
  connect_gap (compile_nonempty F).1 (compile_nonempty F).2 (gap_of_exact F h hb)

theorem connectedCompile_bad (F : EncodedInequality) (h : F.WellFormed) (hb : F.BadUniform) :
    ¬ SetLe (connectedCompile F) := by
  obtain ⟨X,fin,grp,u,hs,hst⟩ := hb
  let v := fun i : Idx F.1 => u i.val
  have he : score (Law.uniform X) v (pos F) (neg F) < 0 := by
    rw [show v = (fun i : Idx F.1 => u i.val) from rfl, score_select F h]
    exact hs
  obtain ⟨ha,hb,hl⟩ := image_gap v (fun i => hst i.val) (pos F) (neg F)
  let d := encodeDB (imageDB v)
  intro hc
  have ht := hc (stretch d) (stretch_set (encode_isSet (isSet_image v)))
  change eval (stretch d) (cone (compile F).1) ≤ eval (stretch d) (cone (compile F).2) at ht
  rw [eval_stretch _ (compile_nonempty F).1,eval_stretch _ (compile_nonempty F).2] at ht
  have hle := Nat.le_of_mul_le_mul_left ht Fintype.card_pos
  unfold d at hle
  rw [eval_left F h,eval_right F h,decode_encode] at hle
  have e := Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hle)
  linarith only [e,hl,he]

theorem connected_gap_reduction :
    ∃ f : Nat.Partrec.Code → Instance, Primrec f ∧ ∀ c, Restricted (f c) ∧
      (Nonhalting c → BagLe (f c)) ∧ ((c.eval 0).Dom → Gap8 (f c)) := by
  obtain ⟨f,p,h⟩ := exact_compiler
  exact ⟨_,connectedCompile_primrec.comp p,fun c => ⟨connectedCompile_shape _ (h c).1,
    fun n => connectedCompile_valid _ (h c).1 ((h c).2.1 n),
    fun d => connectedCompile_exact _ (h c).1 ((h c).2.2 d)⟩⟩

/-- Hardness applies to any extension of either containment predicate from
the restricted class, even with arbitrary answers in the gap. -/
theorem connected_hard {P : Instance → Prop}
    (yes : ∀ w, Restricted w → BagLe w → P w)
    (no : ∀ w, Restricted w → Gap8 w → ¬ P w) : CoREHard P := by
  obtain ⟨f,hp,h⟩ := connected_gap_reduction
  exact ReductionCertificate.hardness hp fun c =>
    ⟨fun hp d => no _ (h c).1 ((h c).2.2 d) hp,fun n => yes _ (h c).1 ((h c).2.1 n)⟩

theorem connected_bag_hard {P : Instance → Prop}
    (h : ∀ w, Restricted w → (P w ↔ BagLe w)) : CoREHard P :=
  connected_hard (fun w hw => (h w hw).mpr)
    (fun w hw g hp => g.not_set (set_of_bag w ((h w hw).mp hp)))

theorem connected_set_hard {P : Instance → Prop}
    (h : ∀ w, Restricted w → (P w ↔ SetLe w)) : CoREHard P :=
  connected_hard (fun w hw b => (h w hw).mpr (set_of_bag w b))
    (fun w hw g hp => g.not_set ((h w hw).mp hp))

/-- A finite signature is a finite set of relation numbers with a prescribed
positive arity for each one. -/
structure Schema where
  names : Finset ℕ
  ar : ℕ → ℕ
  positive : ∀ i ∈ names, 0 < ar i

def Schema.Fits (σ : Schema) (w : Instance) : Prop :=
  ∀ a ∈ w.1 ++ w.2, a.1 ∈ σ.names ∧ a.2.length = σ.ar a.1

def schema (xs : List ℕ) : Schema where
  names := insert 0 (Finset.univ.powerset.image (fun S : Finset (Idx xs) => relName (positions S)))
  ar n := arity xs n + 1
  positive _ _ := Nat.succ_pos _

theorem names_rep {xs : List ℕ} {q : Query (Idx xs)} {w : Word}
    (hr : Represents q w) (a : AtomWord) (ha : a ∈ w) : a.1 ∈ (schema xs).names := by
  obtain ⟨ρ,_,rfl⟩ := hr
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  cases b with
  | full => exact Finset.mem_insert_self _ _
  | aux S f =>
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨S,Finset.mem_powerset.mpr (Finset.subset_univ _),rfl⟩)

theorem connectedCompile_schema (F : EncodedInequality) (h : F.WellFormed) :
    (schema F.1).Fits (connectedCompile F) := by
  letI : Nonempty (Idx F.1) := idx_nonempty F h
  unfold Schema.Fits connectedCompile connect cone
  simp only [← List.map_append]
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have he : b.1 ∈ (schema F.1).names ∧ b.2.length = arity F.1 b.1 := by
    rcases List.mem_append.mp hb with hl|hr
    · exact ⟨names_rep (left_rep F) b hl,
        (arity_rep (properA _ _ (pos_nonempty F h)) (left_rep F) b hl).2⟩
    · exact ⟨names_rep (right_rep F) b hr,
        (arity_rep (properB _ _ (pos_nonempty F h)) (right_rep F) b hr).2⟩
  exact ⟨he.1,by simp [pin,schema,he.2]⟩

theorem fixed_schema_reduction {xs : List ℕ} {f : Nat.Partrec.Code → EncodedInequality}
    (p : Primrec f) (h : ∀ c, (f c).1 = xs ∧ (f c).WellFormed ∧
      (Nonhalting c → (f c).Valid) ∧ ((c.eval 0).Dom → (f c).BadUniform)) :
    ∃ g : Nat.Partrec.Code → Instance, Primrec g ∧ ∀ c,
      (schema xs).Fits (g c) ∧ Restricted (g c) ∧
      (Nonhalting c → BagLe (g c)) ∧ ((c.eval 0).Dom → ¬ SetLe (g c)) := by
  refine ⟨_,connectedCompile_primrec.comp p,?_⟩
  intro c
  obtain ⟨hx,hw,hv,hb⟩ := h c
  exact ⟨hx ▸ connectedCompile_schema (f c) hw, connectedCompile_shape _ hw,
    fun n => connectedCompile_valid _ hw (hv n),fun d => connectedCompile_bad _ hw (hb d)⟩

theorem fixed_schema_hard {xs : List ℕ} {f : Nat.Partrec.Code → EncodedInequality}
    (p : Primrec f) (h : ∀ c, (f c).1 = xs ∧ (f c).WellFormed ∧
      (Nonhalting c → (f c).Valid) ∧ ((c.eval 0).Dom → (f c).BadUniform))
    {P : Instance → Prop}
    (yes : ∀ w, (schema xs).Fits w → Restricted w → BagLe w → P w)
    (no : ∀ w, (schema xs).Fits w → Restricted w → ¬ SetLe w → ¬ P w) :
    CoREHard P := by
  obtain ⟨g,hp,hg⟩ := fixed_schema_reduction p h
  exact ReductionCertificate.hardness hp fun c =>
    ⟨fun hp d => no _ (hg c).1 (hg c).2.1 ((hg c).2.2.2 d) hp,
      fun n => yes _ (hg c).1 (hg c).2.1 ((hg c).2.2.1 n)⟩

end Amplify.CQ.Code
