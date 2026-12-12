import Amplify.GraphFrame

/-! Rigidity of the eight-clique inside the 43-vertex frame.
A clique alone may have spurious images. The odd cycles rule these out. -/
noncomputable section
namespace Amplify.Graph.Anchor.Frames
open Classical

theorem avoids {Z : Type} {H : Simple Z} (f : Frames H) (t : Tag) :
    ¬ ∀ k, ∃ i, f.j t k = f.p i := by
  intro h
  apply cyc_odd (f.j t) (f.p (L t)) (f.p (R t))
  · intro k
    obtain ⟨i,hi⟩ := h k
    by_cases a : i = L t
    · exact Or.inl (hi.trans (congrArg f.p a))
    by_cases b : i = R t
    · exact Or.inr (hi.trans (congrArg f.p b))
    have hu := f.pj (t:=t) k (i:=i) ⟨a,b⟩
    rw [hi] at hu
    exact (H.loop _ hu).elim
  · intro i j e eq
    have hu := f.jj t e
    rw [eq] at hu
    exact H.loop _ hu

variable {X : Type} {g : Raw X} (f : Frames g.graph)

private theorem out_neighbor {i k : K} {w : Out X} {a : K}
    (hi : f.p i = Sum.inr w) (hk : f.p k = Sum.inl a) : link (g.label w) a := by
  have ne : i ≠ k := by intro h; rw [h,hk] at hi; contradiction
  have e := f.pp ne
  rw [hi,hk] at e
  exact e

private theorem out_cross {i k : K} {w v : Out X}
    (hi : f.p i = Sum.inr w) (hk : f.p k = Sum.inr v) (ne : i ≠ k) : g.ext w v := by
  have e := f.pp ne
  rw [hi,hk] at e
  exact e

/-- Relabel any exterior images by the missing endpoints. -/
private def patch (i : K) (t : Tag) (k : K) : K :=
  Sum.elim id (fun _ => if k = i then L t else R t) (f.p k)

private theorem patch_inj {i : K} {w : Out X} (hi : f.p i = Sum.inr w) :
    Function.Injective (patch f i (g.label w)) := by
  intro k l h
  unfold patch at h
  cases hk : f.p k with
  | inl a =>
    cases hl : f.p l with
    | inl b =>
      simp [hk,hl] at h
      exact f.pinj (hk.trans ((congrArg Sum.inl h).trans hl.symm))
    | inr v =>
      have e := out_neighbor f hi hk
      simp only [hk,hl,Sum.elim_inl,Sum.elim_inr,id_eq] at h
      split at h
      · exact (e.1 h).elim
      · exact (e.2 h).elim
  | inr u =>
    cases hl : f.p l with
    | inl b =>
      have e := out_neighbor f hi hl
      simp only [hk,hl,Sum.elim_inl,Sum.elim_inr,id_eq] at h
      split at h
      · exact (e.1 h.symm).elim
      · exact (e.2 h.symm).elim
    | inr v =>
      by_contra ne
      have d := lr (g.label w)
      simp only [hk,hl,Sum.elim_inr] at h
      by_cases ki : k = i
      · have li : l ≠ i := fun e => ne (ki.trans e.symm)
        rw [if_pos ki,if_neg li] at h
        exact d h
      by_cases li : l = i
      · rw [if_neg ki,if_pos li] at h
        exact d h.symm
      exact g.ext_tri (out_cross f hi hk (Ne.symm ki)) (out_cross f hi hl (Ne.symm li))
        (out_cross f hk hl ne)

private theorem no_ext {i : K} {w : Out X} (hi : f.p i = Sum.inr w) : False := by
  have sur := Finite.surjective_of_injective (patch_inj f hi)
  obtain ⟨j,hj⟩ := sur (R (g.label w))
  have ne : i ≠ j := by
    intro h
    subst j
    simp [patch,hi,lr] at hj
  cases ej : f.p j with
  | inl b =>
    have d := out_neighbor f hi ej
    simp [patch,ej] at hj
    exact d.2 hj
  | inr v =>
    have e := out_cross f hi ej ne
    obtain ⟨t,si,sj⟩ := miss i j
    apply f.avoids t
    intro k
    have a := f.pj k si
    have b := f.pj k sj
    rw [hi] at a
    rw [ej] at b
    cases hk : f.j t k with
    | inr u =>
      rw [hk] at a b
      exact (g.ext_tri e a b).elim
    | inl z =>
      rw [hk] at a
      have sz : link (g.label w) z := a
      obtain ⟨l,hl⟩ := sur z
      cases el : f.p l with
      | inl c =>
        simp [patch,el] at hl
        exact ⟨l,by rw [el,hl]⟩
      | inr u =>
        simp only [patch,el,Sum.elim_inr] at hl
        split at hl
        · exact (sz.1 hl.symm).elim
        · exact (sz.2 hl.symm).elim

theorem fixed (i : K) : f.p i = Sum.inl i := by
  have hall (l : K) : ∃ a : K, f.p l = Sum.inl a := by
    cases e : f.p l with
    | inl a => exact ⟨a,rfl⟩
    | inr u => exact (no_ext f e).elim
  choose q eq using hall
  have inj : Function.Injective q := by
    intro k l he
    apply f.pinj
    rw [eq,eq,he]
  have ep (t : Tag) : edge (q (L t)) (q (R t)) := by
    by_contra ne
    apply f.avoids t
    intro k
    cases ek : f.j t k with
    | inl z =>
      obtain ⟨l,hl⟩ := Finite.surjective_of_injective inj z
      exact ⟨l,by rw [eq,hl]⟩
    | inr u =>
      apply False.elim
      apply ne
      apply restrict_pair inj (u:=g.label u)
      intro l hl
      have e := f.pj k hl
      rw [eq,ek] at e
      exact e
  rw [eq,rigid q inj ep]

private theorem in_color {z : Out X} {t : Tag}
    (h : ∀ i, link t i → g.graph.E (f.p i) (.inr z)) : t = g.label z :=
  tag_eq t (g.label z) fun i hi => by
    have a := h i hi
    rw [f.fixed] at a
    exact a

private theorem mixed {t : Tag} {a : K} {z : Out X}
    (h : ∀ i, link t i → g.graph.E (f.p i) (.inl a))
    (k : ∀ i, link t i → g.graph.E (f.p i) (.inr z))
    (e : g.graph.E (.inl a) (.inr z)) : False := by
  have s := in_color f k
  have l : link (g.label z) a := e
  have x := h a (s.symm ▸ l)
  rw [f.fixed] at x
  exact g.graph.loop _ x

theorem root (t : Tag) : ∃ w : Out X, f.j t 0 = .inr w ∧ t = g.label w := by
  cases e : f.j t 0 with
  | inr w =>
    refine ⟨w,rfl,in_color f ?_⟩
    intro i hi; rw [← e]; exact f.pj _ hi
  | inl a =>
    apply False.elim
    apply f.avoids t
    apply cyc_prop
    · intro i j he h
      obtain ⟨b,hb⟩ := h
      rw [f.fixed] at hb
      cases hj : f.j t j with
      | inl z => exact ⟨z,(f.fixed z).symm⟩
      | inr z =>
        have h1 := f.jj t he
        rw [hb,hj] at h1
        exact (mixed f (t:=t)
          (fun _ hi => by rw [← hb]; exact f.pj _ hi)
          (fun _ hi => by rw [← hj]; exact f.pj _ hi) h1).elim
    · exact ⟨a,e.trans (f.fixed _).symm⟩

theorem allowed_out {t : Tag} {z : V X} (h : f.allow t z) :
    ∃ w : Out X, z = .inr w ∧ t = g.label w := by
  cases z with
  | inr w => exact ⟨w,rfl,in_color f h.1⟩
  | inl a =>
    obtain ⟨w,hw,_⟩ := f.root t
    have e := g.graph.sym h.2
    rw [hw] at e
    exact (mixed f h.1 (fun _ hi => by rw [← hw]; exact f.pj _ hi) e).elim

end Amplify.Graph.Anchor.Frames
