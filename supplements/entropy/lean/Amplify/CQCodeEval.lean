import Amplify.CQCodeData

/-! An injective renaming of the variables of a safe typed query is a bijection
onto the variable set of its code. This identifies the two assignment sums. -/
namespace Amplify.CQ.Code
open Classical

variable {xs : List ℕ} {D V : Type}

def emitAtom (ρ : V → ℕ) : Atom (Idx xs) V → AtomWord
  | .full a => (0,xs.attach.map (ρ ∘ a))
  | .aux S a => (relName (positions S), (order S).map (ρ ∘ a))

def emit (q : Query (Idx xs)) (ρ : q.Var → ℕ) := q.body.map (emitAtom ρ)

def Represents (q : Query (Idx xs)) (w : Word) : Prop :=
  ∃ ρ : q.Var → ℕ, Function.Injective ρ ∧ emit q ρ = w

theorem emitAtom_mem {ρ : V → ℕ} {a : Atom (Idx xs) V} {n : ℕ} :
    n ∈ (emitAtom ρ a).2 ↔ ∃ v, ρ v = n ∧ a.Uses v := by
  cases a with
  | full f =>
    constructor
    · intro hn
      obtain ⟨i,_,h⟩ := List.mem_map.mp hn
      exact ⟨f i,h,i,rfl⟩
    · rintro ⟨v,rfl,i,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_attach _ _,rfl⟩
  | aux S f =>
    constructor
    · intro hn
      obtain ⟨i,_,h⟩ := List.mem_map.mp hn
      exact ⟨f i,h,i,rfl⟩
    · rintro ⟨v,rfl,i,rfl⟩
      exact List.mem_map.mpr ⟨i,mem_order _ _,rfl⟩

variable {q : Query (Idx xs)}

theorem vars_emit (hs : q.Safe) (ρ : q.Var → ℕ) (n : ℕ) :
    n ∈ vars (emit q ρ) ↔ ∃ v, ρ v = n := by
  rw [vars,List.mem_toFinset,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,hn⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,_⟩ := emitAtom_mem.mp hn
    exact ⟨v,hv⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨a,ha,hu⟩ := hs v
    exact ⟨emitAtom ρ a, List.mem_map.mpr ⟨a,ha,rfl⟩,
      emitAtom_mem.mpr ⟨v,rfl,hu⟩⟩

noncomputable def renameEquiv (hs : q.Safe) (ρ : q.Var → ℕ) (hi : Function.Injective ρ) :
    q.Var ≃ vars (emit q ρ) :=
  Equiv.ofBijective (fun v => ⟨ρ v, (vars_emit hs ρ _).mpr ⟨v,rfl⟩⟩) (by
    constructor
    · intro v u h
      exact hi (congrArg Subtype.val h)
    · rintro ⟨n,hn⟩
      obtain ⟨v,rfl⟩ := (vars_emit hs ρ _).mp hn
      exact ⟨v,rfl⟩)

theorem subst_map {s : Finset ℕ} (x : s → D) (ρ : V → ℕ)
    (h : ∀ v, ρ v ∈ s) (l : List V) :
    subst x (l.map ρ) = l.map (fun v => x ⟨ρ v,h v⟩) := by
  unfold subst
  induction l with
  | nil => rfl
  | cons v l ih => simp [h, ih]

theorem term_emit (hs : q.Safe) (ρ : q.Var → ℕ) (hi : Function.Injective ρ)
    (d : Data D) (x : vars (emit q ρ) → D) :
    term d (emit q ρ) x = q.term (decodeDB xs d) (x ∘ renameEquiv hs ρ hi) := by
  unfold term emit Query.term
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  have he (v) := (vars_emit hs ρ _).mpr ⟨v,rfl⟩
  cases a with
  | full f =>
    simp only [Function.comp_apply,emitAtom]
    rw [subst_map x (ρ ∘ f) (fun i => he (f i))]
    rfl
  | aux S f =>
    simp only [Function.comp_apply,emitAtom]
    rw [subst_map x (ρ ∘ f) (fun i => he (f i))]
    rfl

theorem eval_rep [Fintype D] {w : Word} (hs : q.Safe) (hr : Represents q w)
    (d : Data D) : eval d w = q.eval (decodeDB xs d) := by
  obtain ⟨ρ, hi, rfl⟩ := hr
  let e := Equiv.arrowCongr (renameEquiv hs ρ hi).symm (Equiv.refl D)
  exact Fintype.sum_equiv e _ _ (term_emit hs ρ hi d)

def arity (xs : List ℕ) : ℕ → ℕ
  | 0 => xs.length
  | r+1 => ((Encodable.decode r : Option (List ℕ)).getD []).length

theorem emit_arity (ρ : V → ℕ) (a : Atom (Idx xs) V) (h : a.Positive) :
    (emitAtom ρ a).2 ≠ [] ∧ (emitAtom ρ a).2.length = arity xs (emitAtom ρ a).1 := by
  cases a with
  | full f =>
    obtain ⟨i⟩ := h
    have hm : (ρ ∘ f) i ∈ xs.attach.map (ρ ∘ f) :=
      List.mem_map.mpr ⟨i, List.mem_attach _ _, rfl⟩
    exact ⟨List.ne_nil_of_mem hm, by simp [emitAtom,arity]⟩
  | aux S f =>
    obtain ⟨i,hi⟩ := h
    have hm : (ρ ∘ f) ⟨i,hi⟩ ∈ (order S).map (ρ ∘ f) :=
      List.mem_map.mpr ⟨⟨i,hi⟩,mem_order _ _,rfl⟩
    exact ⟨List.ne_nil_of_mem hm, by simp [emitAtom,arity,relName,positions]⟩

theorem arity_rep {w : Word} (hq : q.Proper) (hr : Represents q w)
    (a : AtomWord) (ha : a ∈ w) : a.2 ≠ [] ∧ a.2.length = arity xs a.1 := by
  obtain ⟨ρ,_,rfl⟩ := hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact emit_arity ρ b (hq.2 b hb)

theorem legal_rep {r : Query (Idx xs)} {w z : Word} (hq : q.Proper) (hr : r.Proper)
    (hw : Represents q w) (hz : Represents r z) : Legal (w,z) := by
  have he : ∀ a ∈ w ++ z, a.2 ≠ [] ∧ a.2.length = arity xs a.1 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact arity_rep hq hw a h
    · exact arity_rep hr hz a h
  intro a ha
  refine ⟨(he a ha).1,fun b hb e => ?_⟩
  rw [(he a ha).2,(he b hb).2,e]

end Amplify.CQ.Code
