import Amplify.GraphTransfer

/-! Uniform incidence encoding of finite weighted relations. Every atom
has a private numbered path, a relation marker and a blank-slot marker.
Only even path positions touch variables or markers. -/
noncomputable section
namespace Amplify.Graph.Spine
open Classical Anchor

abbrev Idx (k : ℕ) := Fin (2*k+4)
abbrev Piece (k : ℕ) := Bool ⊕ Idx k
abbrev Carrier (k : ℕ) (X A : Type) := X ⊕ A × Piece k
variable {k : ℕ} {X A D B : Type}

def slot (i : Fin k) : Idx k := ⟨2*i.val+2,by omega⟩

theorem slot_inj : Function.Injective (@slot k) := by
  intro a b h
  have e := congrArg Fin.val h
  simp [slot] at e
  omega

theorem slot_ne (i : Fin k) : slot i ≠ 0 := by
  intro h
  have e := congrArg Fin.val h
  simp [slot] at e

def tone : Piece k → Tag
  | .inl false => 4
  | .inl true => 5
  | .inr i => if i.val = 0 then 0 else ⟨i.val%3+1,by omega⟩

def side : Piece k → ℕ
  | .inl _ => 1
  | .inr i => i.val % 2

def near (i j : Idx k) := i.val+1 = j.val ∨ j.val+1 = i.val

def marker (t : Fin k) (v : Fin k → Option X) : Bool → Idx k → Prop
  | false,i => i = slot t
  | true,i => i = 0 ∨ ∃ u, i = slot u ∧ v u = none

def inner (t : Fin k) (v : Fin k → Option X) : Piece k → Piece k → Prop
  | .inl _, .inl _ => False
  | .inl b, .inr i => marker t v b i
  | .inr i, .inl b => marker t v b i
  | .inr i, .inr j => near i j

def touch (v : Fin k → Option X) (x : X) (q : Piece k) :=
  ∃ i, q = .inr (slot i) ∧ v i = some x

theorem tone_low (i : Idx k) : (tone (.inr i)).val < 4 := by
  simp only [tone]
  split <;> simp; omega

theorem tone_ne (i : Piece k) : tone i ≠ 6 := by
  rcases i with b|i
  · cases b <;> simp [tone]
  · have h := tone_low i
    intro e
    rw [e] at h
    contradiction

theorem tone_adj {i j : Idx k} (h : near i j) : tone (.inr i) ≠ tone (.inr j) := by
  unfold near at h
  simp only [tone]
  split <;> split <;> simp <;> omega

theorem marker_even {t : Fin k} {v : Fin k → Option X} {b : Bool} {i : Idx k}
    (h : marker t v b i) : i.val%2 = 0 := by
  cases b
  · change i = slot t at h
    subst i
    simp [slot]
  · change i = 0 ∨ ∃ u, i = slot u ∧ v u = none at h
    rcases h with rfl|⟨u,rfl,_⟩ <;> simp [slot]

theorem inner_side {t : Fin k} {v : Fin k → Option X} {i j : Piece k}
    (h : inner t v i j) : side i + side j = 1 := by
  rcases i with b|i <;> rcases j with c|j
  · exact False.elim h
  · simp [side,marker_even h]
  · simp [side,marker_even h]
  · change near i j at h
    unfold near at h
    simp only [side]
    omega

theorem inner_cross {t : Fin k} {v : Fin k → Option X} {i j : Piece k}
    (h : inner t v i j) : tone i ≠ tone j := by
  rcases i with b|i <;> rcases j with c|j
  · exact False.elim h
  · have a := tone_low j
    intro e
    rw [← e] at a
    cases b <;> simp [tone] at a
  · have a := tone_low i
    intro e
    rw [e] at a
    cases c <;> simp [tone] at a
  · exact tone_adj h

structure Diagram (k : ℕ) (X A : Type) where
  lab : A → Fin k
  inp : A → Fin k → Option X

namespace Diagram
variable (q : Diagram k X A)

def adj : Carrier k X A → Carrier k X A → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr (a,i) => touch (q.inp a) x i
  | .inr (a,i), .inl x => touch (q.inp a) x i
  | .inr (a,i), .inr (b,j) => a = b ∧ inner (q.lab a) (q.inp a) i j

def col : Carrier k X A → Tag := Sum.elim (fun _ => 6) (fun r => tone r.2)
def parity : Carrier k X A → ℕ := Sum.elim (fun _ => 1) (fun r => side r.2)

theorem parity_adj {x y} (h : q.adj x y) : parity x + parity y = 1 := by
  rcases x with x|⟨a,i⟩ <;> rcases y with y|⟨b,j⟩
  · exact False.elim h
  · obtain ⟨u,rfl,_⟩ := h
    simp [parity,side,slot]
  · obtain ⟨u,rfl,_⟩ := h
    simp [parity,side,slot]
  · exact inner_side h.2

def raw : Raw (Carrier k X A) where
  E := q.adj
  col := col
  sym := by
    rintro (x|⟨a,i⟩) (y|⟨b,j⟩) h
    · exact False.elim h
    · exact h
    · exact h
    · obtain ⟨rfl,h⟩ := h
      refine ⟨rfl,?_⟩
      rcases i with u|u <;> rcases j with v|v
      · exact h
      · exact h
      · exact h
      · exact Or.symm h
  loop := fun _ h => by have a := q.parity_adj h; omega
  tri := fun h e f => by
    have a := q.parity_adj h
    have b := q.parity_adj e
    have c := q.parity_adj f
    omega
  cross := by
    rintro (x|⟨a,i⟩) (y|⟨b,j⟩) h
    · exact False.elim h
    · exact Ne.symm (tone_ne j)
    · exact tone_ne i
    · exact inner_cross h.2

end Diagram
end Amplify.Graph.Spine
