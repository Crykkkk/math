import Amplify.CQCodeEval

/-! The list compiler represents the abstract pair of conjunctive queries. -/
namespace Amplify.CQ.Code
variable {xs : List ℕ} {V W : Type}

def jointName (ρ : V → ℕ) (τ : W → ℕ) : V ⊕ W → ℕ
  | .inl v => evenName (ρ v)
  | .inr w => oddName (τ w)

theorem joint_injective {ρ : V → ℕ} {τ : W → ℕ}
    (hρ : Function.Injective ρ) (hτ : Function.Injective τ) :
    Function.Injective (jointName ρ τ) := by
  intro a b he
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [jointName,evenName,oddName] at he
  · exact congrArg Sum.inl (hρ (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (hτ (by omega))

theorem emit_map (q : Query (Idx xs)) (ρ : q.Var → ℕ) (τ : W → ℕ)
    (t : q.Var → W) (g : ℕ → ℕ) (h : ∀ v, τ (t v) = g (ρ v)) :
    (q.body.map (Atom.rename t)).map (emitAtom τ) = rename g (emit q ρ) := by
  simp only [rename, emit, List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> simp [Atom.rename, emitAtom, Function.comp_def,h]

theorem times_rep {q r : Query (Idx xs)} {u w : Word}
    (hq : Represents q u) (hr : Represents r w) :
    Represents (q.times r) (times u w) := by
  obtain ⟨ρ,hρ,rfl⟩ := hq
  obtain ⟨τ,hτ,rfl⟩ := hr
  refine ⟨jointName ρ τ,joint_injective hρ hτ,?_⟩
  unfold emit Query.times times
  rw [List.map_append]
  exact congrArg₂ List.append
    (emit_map q ρ (jointName ρ τ) Sum.inl evenName (fun _ => rfl))
    (emit_map r τ (jointName ρ τ) Sum.inr oddName (fun _ => rfl))

theorem unit_rep (xs : List ℕ) : Represents (Query.unit (Idx xs)) [] :=
  ⟨Empty.elim,fun a => Empty.elim a,rfl⟩

theorem copies_rep {q : Query (Idx xs)} {w : Word} (h : Represents q w) (k : ℕ) :
    Represents (q.copies k) (copies w k) := by
  induction k with
  | zero => exact unit_rep _
  | succ k ih => exact times_rep h ih

theorem block_rep (xs : List ℕ) (P : List (List ℕ)) :
    Represents (oneBlock (P.map (select xs))) (block xs P) := by
  refine ⟨Subtype.val,Subtype.val_injective,?_⟩
  simp only [emit,oneBlock,List.map_cons,List.map_map,block]
  congr 1
  · change (0,xs.attach.map Subtype.val) = (0,xs)
    rw [full_positions]
  · apply List.map_congr_left
    intro s _
    change (relName (positions (select xs s)),positions (select xs s)) = aux xs s
    rw [positions_select]
    rfl

theorem leaf_rep (xs s : List ℕ) (k : ℕ) :
    Represents (oneLeaf k (select xs s)) (List.replicate (k+1) (aux xs s)) := by
  let S := select xs s
  let ρ := fun i : S => i.val.val
  have hi : Function.Injective ρ := fun _ _ h => Subtype.ext (Subtype.ext h)
  refine ⟨ρ,hi,?_⟩
  simp only [emit,oneLeaf,List.map_replicate]
  change List.replicate _ (relName (positions (select xs s)),positions (select xs s)) = _
  rw [positions_select]
  rfl

theorem leaves_rep (xs : List ℕ) (k : ℕ) (P : List (List ℕ)) :
    Represents (allLeaves k (P.map (select xs))) (leaves xs k P) := by
  induction P with
  | nil => exact unit_rep _
  | cons s l ih => exact times_rep (leaf_rep xs s k) ih

def StarMatch (xs : List ℕ) (N : List (List ℕ)) : Prop :=
  let t := Rooted.make (N.map (select xs))
  ∃ ρ : t.q.Var → ℕ, Function.Injective ρ ∧ emit t.q ρ = star xs N ∧
    ∀ i : Idx xs, ρ (t.root i) = rootName i.val N.length

theorem star_match (xs : List ℕ) (N : List (List ℕ)) : StarMatch xs N := by
  induction N with
  | nil =>
    refine ⟨Subtype.val,Subtype.val_injective,?_,fun i => rfl⟩
    change [(0,xs.attach.map Subtype.val)] = [(0,xs)]
    rw [full_positions]
  | cons s l ih =>
    obtain ⟨ρ, hρ, he, hr⟩ := ih
    let S := select xs s
    let t := Rooted.make (l.map (select xs))
    let τ := fun i : Outside S => i.val.val
    let η := jointName ρ τ
    have hτ : Function.Injective τ := fun _ _ h => Subtype.ext (Subtype.ext h)
    refine ⟨η,joint_injective hρ hτ,?_,?_⟩
    · have hhead : emitAtom η (Atom.full (Rooted.fill S (Sum.inl ∘ t.root) Sum.inr)) =
          newRow xs s l.length := by
        let f := fun i => if i ∈ s then evenName (rootName i l.length) else oddName i
        have ha : η ∘ Rooted.fill S (Sum.inl ∘ t.root) Sum.inr =
            fun i : Idx xs => f i.val := by
          funext i
          by_cases hi : i.val ∈ s <;>
            simp [Rooted.fill,S,hi,f,η,jointName,τ,t,hr]
        rw [emitAtom,ha,List.attach_map_val]
        rfl
      have hrest := emit_map t.q ρ η Sum.inl evenName (fun _ => rfl)
      change emit t.q ρ = star xs l at he
      rw [he] at hrest
      exact congrArg₂ List.cons hhead hrest
    · intro i
      change evenName (ρ (t.root i)) = evenName (rootName i.val l.length)
      exact congrArg evenName (hr i)

theorem star_rep (xs : List ℕ) (N : List (List ℕ)) :
    Represents (Rooted.make (N.map (select xs))).q (star xs N) := by
  obtain ⟨ρ,hρ,he,_⟩ := star_match xs N
  exact ⟨ρ,hρ,he⟩

theorem left_rep (F : EncodedInequality) :
    Represents (queryA (pos F) (neg F)) (compile F).1 := by
  unfold queryA neg
  rw [List.length_map]
  exact copies_rep (block_rep _ _) _

theorem right_rep (F : EncodedInequality) :
    Represents (queryB (pos F) (neg F)) (compile F).2 := by
  unfold queryB neg
  rw [List.length_map]
  exact times_rep (star_rep _ _) (leaves_rep _ _ _)

end Amplify.CQ.Code
