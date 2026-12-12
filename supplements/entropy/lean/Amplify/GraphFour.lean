import Amplify.GraphEncode

/-! Four finite conjunctive diagrams, represented by four ordinary connected
simple graphs. No promise on the host and no promise on relation weights. -/
noncomputable section
namespace Amplify.Graph.Spine.Diagram
open Classical Anchor
variable {X A D B Y C Z F : Type} {k : ℕ} (q : Diagram k X A)

structure Proper : Prop where
  vars : Nonempty X
  atoms : Nonempty A
  used : ∀ x, ∃ a i, q.inp a i = some x

theorem live (hq : q.Proper) : Live q.raw := by
  rintro (x|⟨a,b|i⟩)
  · obtain ⟨u,j,e⟩ := hq.used x
    exact ⟨.inr (u,.inr (slot j)),j,rfl,e⟩
  · cases b
    · exact ⟨.inr (a,.inr (slot (q.lab a))),rfl,rfl⟩
    · exact ⟨.inr (a,.inr 0),rfl,Or.inl rfl⟩
  · by_cases e : i.val = 0
    · exact ⟨.inr (a,.inl true),rfl,Or.inl (Fin.ext e)⟩
    · let j : Idx k := ⟨i.val-1,by omega⟩
      exact ⟨.inr (a,.inr j),rfl,Or.inr (by dsimp [j]; omega)⟩

theorem uses (hq : q.Proper) : Uses q.raw (fun _ => True) := by
  obtain ⟨a⟩ := hq.atoms
  obtain ⟨x⟩ := hq.vars
  intro t
  refine ⟨fun _ => ?_,fun _ => trivial⟩
  fin_cases t
  · exact ⟨.inr (a,.inr 0),rfl⟩
  · exact ⟨.inr (a,.inr ⟨3,by omega⟩),by apply Fin.ext; change 3%3+1 = (1:ℕ); decide⟩
  · exact ⟨.inr (a,.inr ⟨1,by omega⟩),rfl⟩
  · exact ⟨.inr (a,.inr ⟨2,by omega⟩),rfl⟩
  · exact ⟨.inr (a,.inl false),rfl⟩
  · exact ⟨.inr (a,.inl true),rfl⟩
  · exact ⟨.inl x,rfl⟩

theorem small_diameter : DiameterTwo q.raw.graph := diameter _

variable (a : Diagram k D B) (b : Diagram k Y C) (c : Diagram k Z F)
  [Fintype X] [Fintype A] [Fintype D] [Fintype B]
  [Fintype Y] [Fintype C] [Fintype Z] [Fintype F]

def TableHolds (m n : ℕ) : Prop :=
  ∀ {T : Type} [Fintype T] (w : Table k T),
    Cmp m n (q.eval w) (a.eval w) (b.eval w) (c.eval w)

theorem four_graphs {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hq : q.Proper) (ha : a.Proper) (hb : b.Proper) (hc : c.Proper) :
    Holds q.raw a.raw b.raw c.raw m n ↔ TableHolds q a b c m n := by
  constructor
  · intro h T _ w
    have e := on_typed q.raw a.raw b.raw c.raw (fun _ => True)
      ⟨q.live hq,q.uses hq⟩ ⟨a.live ha,a.uses ha⟩ ⟨b.live hb,b.uses hb⟩
      ⟨c.live hc,c.uses hc⟩ h (encode w).raw
    rw [typed_eval,typed_eval,typed_eval,typed_eval] at e
    exact e
  · intro h
    apply of_lists q.raw a.raw b.raw c.raw hm hn
    intro T _ _ H L
    rw [list_eval,list_eval,list_eval,list_eval]
    exact h (decode H L k)

theorem four_densities {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hq : q.Proper) (ha : a.Proper) (hb : b.Proper) (hc : c.Proper)
    (e1 : Fintype.card (Carrier k X A) = Fintype.card (Carrier k D B))
    (e2 : Fintype.card (Carrier k X A) = Fintype.card (Carrier k Y C))
    (e3 : Fintype.card (Carrier k X A) = Fintype.card (Carrier k Z F)) :
    (∀ {T : Type} [Fintype T] [Nonempty T] (H : Simple T),
      density q.raw.graph H ^ (m+1+n) ≤
        density a.raw.graph H ^ m * density b.raw.graph H * density c.raw.graph H ^ n) ↔
        TableHolds q a b c m n := by
  rw [← four_graphs q a b c hm hn hq ha hb hc]
  exact ⟨fun h _ _ _ H => (density_iff q.raw a.raw b.raw c.raw e1 e2 e3 H).mp (h H),
    fun h _ _ _ H => (density_iff q.raw a.raw b.raw c.raw e1 e2 e3 H).mpr (h H)⟩

end Amplify.Graph.Spine.Diagram
