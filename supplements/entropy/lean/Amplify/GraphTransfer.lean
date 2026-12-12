import Amplify.GraphErase
import Amplify.GraphMenu

/-! Transfer to four ordinary simple graphs. All outputs have diameter
at most two. No structural hypothesis is imposed on the test host. -/
noncomputable section
namespace Amplify.Graph.Anchor
open Classical

variable {X Y Z U W : Type}

def DiameterTwo (G : Simple X) := ∀ x y, x = y ∨ G.E x y ∨ ∃ z, G.E x z ∧ G.E z y

private theorem common : ∀ t u, ∃ i, link t i ∧ link u i := by decide
private theorem spare : ∀ t i, ∃ j, i ≠ j ∧ link t j := by decide

theorem diameter (g : Raw X) : DiameterTwo g.graph := by
  rintro (i|x) (j|y)
  · by_cases h : i = j
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr (Or.inl h)
  · obtain ⟨k,h,e⟩ := spare (g.label y) i
    exact Or.inr (Or.inr ⟨.inl k,h,e⟩)
  · obtain ⟨k,h,e⟩ := spare (g.label x) j
    exact Or.inr (Or.inr ⟨.inl k,e,Ne.symm h⟩)
  · obtain ⟨k,h,e⟩ := common (g.label x) (g.label y)
    exact Or.inr (Or.inr ⟨.inl k,h,e⟩)

variable (g : Raw X) (a : Raw Y) (b : Raw U) (c : Raw W) {m n : ℕ}

def Holds (m n : ℕ) :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] (H : Simple Z),
    Cmp m n (hom g.graph H) (hom a.graph H) (hom b.graph H) (hom c.graph H)

variable [Fintype X] [Fintype Y] [Fintype U] [Fintype W]

theorem of_lists (hm : 0 < m) (hn : 0 < n)
    (h : ∀ {Z : Type} [Fintype Z] [Nonempty Z] (H : Simple Z) (L : Tag → Z → Prop),
      Cmp m n (listed g H L) (listed a H L) (listed b H L) (listed c H L)) :
    Holds g a b c m n := by
  intro Z _ _ H
  rw [split_count,split_count,split_count,split_count]
  exact holder (x:=fun f : Frames H => listed g H f.allow)
    (a:=fun f => listed a H f.allow) (b:=fun f => listed b H f.allow)
    (c:=fun f => listed c H f.allow) hm hn fun f => h H f.allow

theorem on_typed (L : Tag → Prop)
    (hg : Live g ∧ Uses g L) (ha : Live a ∧ Uses a L)
    (hb : Live b ∧ Uses b L) (hc : Live c ∧ Uses c L)
    (h : Holds g a b c m n) [Fintype Z] (d : Raw Z) :
    Cmp m n (typed g d) (typed a d) (typed b d) (typed c d) := by
  letI : Nonempty (V Z) := ⟨.inl 0⟩
  have e := h d.graph
  rw [encoded_count g d L hg.1 hg.2,encoded_count a d L ha.1 ha.2,
    encoded_count b d L hb.1 hb.2,encoded_count c d L hc.1 hc.2] at e
  exact (cmp_scale (multiplier_pos d L)).mp e

def density (G : Simple X) [Fintype Z] (H : Simple Z) :=
  (hom G H : ℝ) / (Fintype.card Z : ℝ) ^ Fintype.card X

theorem density_iff (ea : Fintype.card X = Fintype.card Y)
    (eb : Fintype.card X = Fintype.card U) (ec : Fintype.card X = Fintype.card W)
    [Fintype Z] [Nonempty Z] (H : Simple Z) :
    density g.graph H ^ (m+1+n) ≤
      density a.graph H ^ m * density b.graph H * density c.graph H ^ n ↔
    Cmp m n (hom g.graph H) (hom a.graph H) (hom b.graph H) (hom c.graph H) := by
  have hZ : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [density,V,Out,Fintype.card_sum,← ea,← eb,← ec,div_pow,div_mul_div_comm]
  rw [show ∀ d : ℝ, d^m*d*d^n = d^(m+1+n) by intro d; rw [pow_add,pow_succ],
    div_le_div_iff_of_pos_right (by positivity)]
  unfold Cmp
  exact_mod_cast Iff.rfl

end Amplify.Graph.Anchor
