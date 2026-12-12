import Amplify.GraphTree

/-! Undirected simple graphs on arbitrary carriers. The constant frame has
eight clique vertices and one 5-cycle for each of the seven tags. -/
noncomputable section
namespace Amplify.Graph.Anchor
open Classical

structure Simple (X : Type) where
  E : X → X → Prop
  sym : ∀ {x y}, E x y → E y x
  loop : ∀ x, ¬ E x x

structure Raw (X : Type) extends Simple X where
  col : X → Tag
  tri : ∀ {x y z}, E x y → E x z → ¬ E y z
  cross : ∀ {x y}, E x y → col x ≠ col y

abbrev Out (X : Type) := (Tag × I) ⊕ X
abbrev V (X : Type) := K ⊕ Out X
variable {X Y Z : Type}

namespace Raw
variable (g : Raw X)

def label : Out X → Tag
  | .inl a => a.1
  | .inr x => g.col x

def ext : Out X → Out X → Prop
  | .inl a, .inl b => a.1 = b.1 ∧ cyc a.2 b.2
  | .inl a, .inr y => a.1 = g.col y ∧ a.2 = 0
  | .inr x, .inl b => b.1 = g.col x ∧ b.2 = 0
  | .inr x, .inr y => g.E x y

theorem ext_sym {u v : Out X} (h : g.ext u v) : g.ext v u := by
  cases u <;> cases v
  · exact ⟨h.1.symm,cyc_symm h.2⟩
  · exact h
  · exact h
  · exact g.sym h

theorem ext_loop (u : Out X) : ¬ g.ext u u := by
  cases u with
  | inl a => exact fun h => cyc_loop _ h.2
  | inr x => exact g.loop x

theorem ext_tri {u v w : Out X} (a : g.ext u v) (b : g.ext u w) (c : g.ext v w) : False := by
  cases u <;> cases v <;> cases w <;> simp only [ext] at a b c
  · exact cyc_tri _ _ _ a.2 b.2 c.2
  · exact cyc_loop 0 (by simpa only [b.2,c.2] using a.2)
  · exact cyc_loop 0 (by simpa only [a.2,c.2] using b.2)
  · exact g.cross c (a.1.symm.trans b.1)
  · exact cyc_loop 0 (by simpa only [a.2,b.2] using c.2)
  · exact g.cross b (a.1.symm.trans c.1)
  · exact g.cross a (b.1.symm.trans c.1)
  · exact g.tri a b c

def adj : V X → V X → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr w => link (g.label w) i
  | .inr w, .inl i => link (g.label w) i
  | .inr u, .inr w => g.ext u w

def graph : Simple (V X) where
  E := g.adj
  sym := by
    intro a b h
    cases a <;> cases b
    · exact Ne.symm h
    · exact h
    · exact h
    · exact g.ext_sym h
  loop := by
    intro a
    cases a
    · exact fun h => h rfl
    · exact g.ext_loop _

end Raw

/-- A map of the common frame into any simple host. -/
def Frames (H : Simple Z) := {f : (K → Z) × (Tag → I → Z) //
  (∀ i j, i ≠ j → H.E (f.1 i) (f.1 j)) ∧
  (∀ t i k, link t i → H.E (f.1 i) (f.2 t k)) ∧
  (∀ t k l, cyc k l → H.E (f.2 t k) (f.2 t l))}

instance [Fintype Z] (H : Simple Z) : Fintype (Frames H) := by
  unfold Frames; infer_instance

namespace Frames
variable {H : Simple Z} (f : Frames H)
def p := f.val.1
def j := f.val.2

theorem pp {i l} (h : i ≠ l) : H.E (f.p i) (f.p l) := f.property.1 i l h
theorem pj {t i} (k) (h : link t i) : H.E (f.p i) (f.j t k) := f.property.2.1 t i k h
theorem jj (t) {k l} (h : cyc k l) : H.E (f.j t k) (f.j t l) := f.property.2.2 t k l h

def allow (t : Tag) (z : Z) :=
  (∀ i, link t i → H.E (f.p i) z) ∧ H.E (f.j t 0) z

theorem pinj : Function.Injective f.p := by
  intro i j h
  by_contra hn
  have hp := f.pp hn
  rw [h] at hp
  exact H.loop _ hp

def standard (g : Raw X) : Frames g.graph :=
  ⟨(Sum.inl,fun t i => Sum.inr (Sum.inl (t,i))),fun _ _ h => h,fun _ _ _ h => h,
    fun _ _ _ h => ⟨rfl,h⟩⟩

end Frames
end Amplify.Graph.Anchor
