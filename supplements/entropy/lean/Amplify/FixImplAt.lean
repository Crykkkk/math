import Amplify.FixImplRules

/-! Assemble all placement tests and read them on actual chain segments. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

variable [Fintype Q] [Fintype A] [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {δ : ℝ} {z : ℤ} {x : Cfg Q A} {t : ℕ}
    {r : Tag M} {w : Board M L}

theorem offsite (a : A) (r : Tag M) (z : ℤ) (x : Cfg Q A) (c : Column)
    {b : ℤ} (hb : b ∈ (w.tape a r z x).sites) (no : b ≠ z) (ny : b ≠ z+offset r.dir) :
    ∃ i, (r.both = true ∨ i = r.dir) ∧ (w.tape a r z x).mask c b = masks (w.u b) r c i := by
  let d := (w.tape a r z x).index b
  have hd : d = (b-z) * offset r.dir := rfl
  have n0 : d ≠ 0 := by rw [hd]; cases r.dir <;> simp [offset] <;> omega
  have n1 : d ≠ 1 := by
    rw [hd]
    cases e : r.dir <;> simp [offset,e] at ny ⊢ <;> omega
  unfold Rect.Tape.mask
  dsimp only
  rw [if_neg n0,if_neg n1]
  by_cases positive : 0 < d
  · refine ⟨r.dir,.inr rfl,?_⟩
    rw [if_pos positive]
    have loc_eq : loc z r.dir d.toNat = b := by
      cases h : r.dir <;> simp [loc,offset,h] at hd ⊢ <;> omega
    change univ.sup (fun j => w.u (loc z r.dir d.toNat) (.p (port r c j) r.dir)) = _
    rw [loc_eq]; rfl
  · have both : r.both = true := by
      by_contra hn
      cases e : r.dir <;>
        simp [Rect.Tape.sites,Rect.Tape.left,Rect.Tape.right,Board.tape,hn,e,offset] at hb hd <;>
        omega
    refine ⟨!r.dir,.inl both,?_⟩
    rw [if_neg positive]
    have loc_eq : loc z (!r.dir) (-d).toNat = b := by
      cases h : r.dir <;> simp [loc,offset,h] at hd ⊢ <;> omega
    change univ.sup (fun j => w.u (loc z (!r.dir) (-d).toNat) (.p (port r c j) (!r.dir))) = _
    rw [loc_eq]; rfl

theorem WithinBoard.tests (ok : WithinBoard H δ a w t)
    (p : Located t z x) (h : applies a r x) : (w.tape a r z x).Tests H δ where
  full b _ := Finset.sup_le fun i _ => le_sup (f:=w.u b) (mem_univ (SiteKey.x (M:=M) i))
  within b hb := (ok _ (Board.inside w a r p hb)).single.1
  state c := (ok _ p.head).single.2.1 c _
  popped c := ok.stack_background p r.dir c
  retained hb c := by
    change r.both = true at hb
    have hq : (w.tape a r z x).q = (x.stack (!r.dir)).length := if_pos hb
    rw [hq]
    have hl (d : ℕ) : (w.tape a r z x).keepPos d = loc z (!r.dir) d := by
      change z - (d:ℤ) * offset r.dir = _
      simp [loc,sub_eq_add_neg]
    simp only [hl]
    exact ok.stack_background p (!r.dir) c
  central c := ⟨((ok _ p.head).root r c).1,((ok _ p.head).root r c).2.1⟩
  side c b hb n y := by
    obtain ⟨i,hi,hm⟩ := offsite a r z x c hb n y
    rw [hm]
    have h' := (ok _ (Board.inside w a r p hb)).tail r c i hi
    exact ⟨h'.1,h'.2.1⟩
  decoder c := by
    rw [Board.top_eq a c h]
    exact ((ok _ p.head).root r c).2.2.1
  rules c := ok.rules p h c

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : Values M (Obs Ω)}
  {lo hi : ℤ} (C : Chain μ (packets v) lo hi)

theorem at_chain (h : Laws (bound μ.H δ) a v)
    (hl : lo < -(t:ℤ)-1) (hr : (t:ℤ)+1 < hi) :
    WithinBoard C.law.H δ a (board C) t := by
  intro b hb
  obtain ⟨l,r⟩ := mem_Icc.mp hb
  exact board_at C h b (hl.trans_le l) (lt_of_le_of_lt r hr)

theorem on_tape (h : Laws (bound μ.H δ) a v)
    (hl : lo < -(t:ℤ)-1) (hr : (t:ℤ)+1 < hi)
    (p : Located t z x) (ha : applies a r x)
    {shape : Rect.Tape (Obs C.Γ) r.k r.l → Prop}
    (hs : shape ((board C).tape a r z x))
    {b : ℝ} {f : Fin r.l → ℝ}
    (hb : b ≤ (board C).total C.law.H r.both z x)
    (hf : ∀ j, (board C).total C.law.H r.both (z+offset r.dir) (successor a r x j) ≤ f j) :
    OnTape C δ r.k r.l b f shape := by
  obtain ⟨l,r'⟩ := Board.limits (board C) a r p
  refine ⟨_,hs,(at_chain C h hl hr).tests p ha,hl.le.trans l,r'.trans hr.le,board_packet C,?_,?_⟩
  · rw [Board.before_eq]
    exact hb
  · intro j
    rw [Board.after_eq]
    exact hf j

end Amplify.Fixed.Impl
