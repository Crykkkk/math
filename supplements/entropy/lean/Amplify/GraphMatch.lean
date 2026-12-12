import Amplify.GraphList

/-! Colored maps into another incidence encoding must preserve every path
index. The two extra marker vertices determine the relation and omitted slots. -/
noncomputable section
namespace Amplify.Graph.Spine
open Classical Anchor
variable {X A D B : Type} {k : ℕ}

theorem tone_mark {b : Bool} {z : Piece k} (e : tone (k:=k) (.inl b) = tone z) :
    z = .inl b := by
  rcases z with c|i
  · cases b <;> cases c <;> simp [tone] at *
  · have h := tone_low i
    rw [← e] at h
    cases b <;> simp [tone] at h

theorem tone_path {i : Idx k} {z : Piece k} (e : tone (.inr i) = tone z) :
    ∃ j : Idx k, z = .inr j := by
  rcases z with b|j
  · have h := tone_mark e.symm
    contradiction
  · exact ⟨j,rfl⟩

theorem tone_zero {z : Piece k} (e : tone (.inr (0 : Idx k)) = tone z) :
    z = .inr 0 := by
  obtain ⟨j,rfl⟩ := tone_path e
  simp only [tone,Fin.val_zero,ite_true] at e
  split at e
  next h => exact congrArg Sum.inr (Fin.ext h)
  next h => have ee := congrArg Fin.val e; simp at ee

theorem tone_next {i j l : Idx k} (s : i.val + 1 = j.val)
    (e : tone (.inr j) = tone (.inr l)) (a : near i l) : l = j := by
  have h := congrArg Fin.val e
  unfold near at a
  simp only [tone] at h
  apply Fin.ext
  split at h <;> split at h <;> simp at h <;> omega

namespace Diagram
variable (d : Diagram k D B)
def colors (t : Tag) (z : Carrier k D B) := t = col z

def incl : D ≃ Dom (colors (k:=k) (D:=D) (B:=B)) := by
  let f : D → Dom (colors (k:=k) (D:=D) (B:=B)) := fun x => ⟨.inl x,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Sum.inl.inj (congrArg Subtype.val h)
  · rintro ⟨x,h⟩
    rcases x with y|⟨b,i⟩
    · exact ⟨y,rfl⟩
    · exact (tone_ne i (Eq.symm h)).elim

variable (t : Fin k) (v : Fin k → Option D)
abbrev Matches := Choices d.raw.toSimple colors t (row incl v)

theorem at_piece (f : d.Matches t v) (i : Piece k) :
    ∃ (b : B) (j : Piece k), f.val i = .inr (b,j) ∧ tone i = tone j := by
  have a := f.property.1 i
  cases h : f.val i with
  | inl y =>
    rw [h] at a
    exact (tone_ne i a).elim
  | inr z =>
    rw [h] at a
    exact ⟨z.1,z.2,rfl,a⟩

theorem stick (f : d.Matches t v) : ∃ b : B, ∀ i : Piece k, f.val i = .inr (b,i) := by
  obtain ⟨b,z,hz,e⟩ := d.at_piece t v f (.inr 0)
  rw [tone_zero e] at hz
  have path (m : ℕ) (hm : m < 2*k+4) :
      f.val (.inr ⟨m,hm⟩) = .inr (b,.inr ⟨m,hm⟩) := by
    induction m with
    | zero => exact hz
    | succ m ih =>
      let i : Idx k := ⟨m,by omega⟩
      let j : Idx k := ⟨m+1,hm⟩
      obtain ⟨c,q,hq,eq⟩ := d.at_piece t v f (.inr j)
      obtain ⟨l,rfl⟩ := tone_path eq
      have a := f.property.2.1 (.inr i) (.inr j) (Or.inl rfl)
      rw [show f.val (.inr i) = .inr (b,.inr i) from ih i.isLt,hq] at a
      have bc : b = c := a.1
      have lj : l = j := tone_next (i:=i) rfl eq a.2
      rw [← bc,lj] at hq
      exact hq
  refine ⟨b,?_⟩
  rintro (u|i)
  · obtain ⟨c,q,hq,eq⟩ := d.at_piece t v f (.inl u)
    rw [tone_mark eq] at hq
    have m : ∃ i, marker t (row (incl (k:=k) (B:=B)) v) u i := by
      cases u
      · exact ⟨slot t,rfl⟩
      · exact ⟨0,Or.inl rfl⟩
    obtain ⟨i,hi⟩ := m
    have a := f.property.2.1 (.inr i) (.inl u) hi
    rw [show f.val (.inr i) = .inr (b,.inr i) from path i.val i.isLt,hq] at a
    have bc : b = c := a.1
    rw [← bc] at hq
    exact hq
  · exact path i.val i.isLt

theorem recover (f : d.Matches t v) {b : B} (e : ∀ i, f.val i = .inr (b,i)) :
    d.lab b = t ∧ d.inp b = v := by
  constructor
  · have a := f.property.2.1 (.inl false) (.inr (slot t)) rfl
    rw [e,e] at a
    exact (slot_inj a.2).symm
  · funext u
    cases hu : v u with
    | none =>
      have a := f.property.2.1 (.inl true) (.inr (slot u))
        (Or.inr ⟨u,rfl,by simp [row,hu]⟩)
      rw [e,e] at a
      have z : marker (d.lab b) (d.inp b) true (slot u) := a.2
      rcases z with z | ⟨i,hi,hh⟩
      · exact (slot_ne u z).elim
      · rw [slot_inj hi]; exact hh
    | some y =>
      have a := f.property.2.2 u (incl y) (by simp [row,hu])
      rw [e] at a
      have z : touch (d.inp b) y (.inr (slot u)) := a
      obtain ⟨i,hi,hh⟩ := z
      rw [slot_inj (Sum.inr.inj hi)]
      exact hh

end Diagram
end Amplify.Graph.Spine
