import Amplify.GraphSpine

/-! Decode an arbitrary list-constrained simple host into a weighted table.
Slots have a distinguished blank, separate from every domain element. -/
noncomputable section
namespace Amplify.Graph.Spine
open Classical Anchor

variable {k : ℕ} {X A D Z : Type}

abbrev Table (k : ℕ) (D : Type) := Fin k → (Fin k → Option D) → ℕ

def row (x : X → D) (v : Fin k → Option X) := fun i => (v i).map x

def Diagram.eval [Fintype X] [Fintype A] [Fintype D] (q : Diagram k X A) (w : Table k D) :=
  ∑ x : X → D, ∏ a, w (q.lab a) (row x (q.inp a))

variable (H : Simple Z) (L : Tag → Z → Prop)

abbrev Dom := {z : Z // L 6 z}

abbrev Choices (t : Fin k) (v : Fin k → Option (Dom L)) :=
  {f : Piece k → Z // (∀ i, L (tone i) (f i)) ∧
    (∀ i j, inner t v i j → H.E (f i) (f j)) ∧
    ∀ i z, v i = some z → H.E z.val (f (.inr (slot i)))}

def decode (k : ℕ) : Table k (Dom L) := fun t v => Nat.card (Choices H L t v)

theorem inner_map (x : X → D) (v : Fin k → Option X) (t : Fin k) (i j : Piece k) :
    inner t (row x v) i j ↔ inner t v i j := by
  rcases i with b|i <;> rcases j with c|j
  · rfl
  · cases b <;> simp [inner,marker,row]
  · cases c <;> simp [inner,marker,row]
  · rfl

namespace Diagram
variable (q : Diagram k X A)
abbrev Config := Σ x : X → Dom L, ∀ a, Choices H L (q.lab a) (row x (q.inp a))

def read (f : Listed q.raw H L) : Config H L q := by
  let x : X → Dom L := fun i => ⟨f.val (.inl i),f.property.1 (.inl i)⟩
  refine ⟨x,fun a => ⟨fun i => f.val (.inr (a,i)),fun i => f.property.1 (.inr (a,i)),?_,?_⟩⟩
  · intro i j h
    exact f.property.2 _ _ ⟨rfl,(inner_map x _ _ _ _).mp h⟩
  · intro i z h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact f.property.2 (.inl y) _ ⟨i,rfl,hy⟩

def write (r : Config H L q) : Listed q.raw H L := by
  obtain ⟨x,w⟩ := r
  refine ⟨Sum.elim (fun i => (x i).val) (fun u => (w u.1).val u.2),?_,?_⟩
  · rintro (y|⟨a,i⟩)
    · exact (x y).property
    · exact (w a).property.1 i
  · rintro (y|⟨a,i⟩) (z|⟨b,j⟩) h
    · exact False.elim h
    · obtain ⟨u,rfl,hu⟩ := h
      exact (w b).property.2.2 u (x y) (by simp [row,hu])
    · obtain ⟨u,rfl,hu⟩ := h
      exact H.sym ((w a).property.2.2 u (x z) (by simp [row,hu]))
    · obtain ⟨rfl,h⟩ := h
      exact (w a).property.2.1 _ _ ((inner_map x _ _ _ _).mpr h)

def listEquiv : Listed q.raw H L ≃ Config H L q where
  toFun := read H L q
  invFun := write H L q
  left_inv f := by
    apply Subtype.ext
    funext v
    rcases v with y|⟨a,i⟩ <;> rfl
  right_inv := by rintro ⟨x,w⟩; rfl

theorem list_eval [Fintype Z] [Fintype X] [Fintype A] :
    listed q.raw H L = q.eval (decode H L k) := by
  have aux {Y : Type} [Fintype Y] (g : Raw Y) :
      listed g H L = Nat.card (Listed g H L) := Nat.card_eq_fintype_card.symm
  rw [aux,Nat.card_congr (listEquiv H L q)]
  simp only [Config,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_pi,eval,decode]

end Diagram
end Amplify.Graph.Spine
