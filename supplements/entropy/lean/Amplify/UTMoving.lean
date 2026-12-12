import Amplify.UTRunRules
import Amplify.UTRestBoard

/-! All instructions now have the same bound, using only the active
interval on the common extension. A positive or negative direction is
selected afresh at every step. -/
noncomputable section
namespace Amplify.UT
open Classical Finset
open U (Table Rule Column bound port)
open Fixed.Rect (Reads Delivery Stack Evidence Instruction)
variable {Q A I L : Type} {T : Table Q A I}
    {z lo hi : ℤ} {s t : St A} {i : I} {H : L → ℝ} {δ : ℝ}
    [SemilatticeSup L] [OrderBot L] {w : Board T L}
    [Fintype Q] [Fintype A] [Fintype I]

theorem offsite (c : Column) {b : ℤ} (hb : b ∈ (w.tape i z s t).sites)
    (no : b ≠ z) (ny : b ≠ z+offset (T.rule i).dir) :
    ∃ d, (T.rule i).active d ∧ (w.tape i z s t).mask c b = U.masks (w.u b) i c d := by
  let d := (w.tape i z s t).index b
  have hd : d = (b-z) * offset (T.rule i).dir := rfl
  have n0 : d ≠ 0 := by rw [hd]; cases (T.rule i).dir <;> simp [offset] <;> omega
  have n1 : d ≠ 1 := by
    rw [hd]
    cases e : (T.rule i).dir <;> simp [offset,e] at ny ⊢ <;> omega
  unfold Tape.mask
  dsimp only
  rw [if_neg n0,if_neg n1]
  by_cases positive : 0 < d
  · have pop : (T.rule i).pop = true := by
      by_contra hn
      cases e : (T.rule i).dir <;>
        simp [Tape.sites,Tape.left,Tape.right,Board.tape,hn,e,offset] at hb hd <;> omega
    refine ⟨(T.rule i).dir,(T.rule i).active_pop pop,?_⟩
    rw [if_pos positive]
    have loc_eq : loc z (T.rule i).dir d.toNat = b := by
      cases h : (T.rule i).dir <;> simp [loc,offset,h] at hd ⊢ <;> omega
    change univ.sup (fun j => w.u (loc z (T.rule i).dir d.toNat)
      (.p (port T i c j) (T.rule i).dir)) = _
    rw [loc_eq]; rfl
  · have push : (T.rule i).push = true := by
      by_contra hn
      cases e : (T.rule i).dir <;>
        simp [Tape.sites,Tape.left,Tape.right,Board.tape,hn,e,offset] at hb hd <;> omega
    refine ⟨!(T.rule i).dir,(T.rule i).active_push push,?_⟩
    rw [if_neg positive]
    have loc_eq : loc z (!(T.rule i).dir) (-d).toNat = b := by
      cases h : (T.rule i).dir <;> simp [loc,offset,h] at hd ⊢ <;> omega
    change univ.sup (fun j => w.u (loc z (!(T.rule i).dir) (-d).toNat)
      (.p (port T i c j) (!(T.rule i).dir))) = _
    rw [loc_eq]; rfl

namespace InBounds
variable (ok : InBounds H δ w lo hi)
include ok

theorem tests (nn : 0 ≤ δ) (p : Fits lo hi (T.rule i) z s) (h : Enabled (T.rule i) s t)
    (m : (T.rule i).moving = true) : (w.tape i z s t).Tests H δ where
  full b _ := w.full b
  within b hb := (ok _ (w.inside t m p hb)).single.1
  state _ c := (ok _ p.head).single.2.1 c _
  popped _ c := by
    by_cases e : (T.rule i).pop = true
    · simp only [Board.tape,Board.evidenceAt,if_pos e]
      exact ok.stack_background p _ ((T.rule i).active_pop e) c
    · simp only [Board.tape,Board.evidenceAt,if_neg e]
      constructor
      · intro d _
        simp only [dummy]
        rw [condH_zero H bot_le]
        exact nn
      · intro d hd; omega
  retained hb _ c := by
    change (T.rule i).push = true at hb
    have hq : (w.tape i z s t).q = (s (!(T.rule i).dir)).length := if_pos hb
    rw [hq]
    have hl (d : ℕ) : (w.tape i z s t).keepPos d = loc z (!(T.rule i).dir) d := by
      change z - (d:ℤ) * offset (T.rule i).dir = _
      simp [loc,sub_eq_add_neg]
    simp only [hl]
    exact ok.stack_background p _ ((T.rule i).active_push hb) c
  central c := ⟨((ok _ p.head).root i c m).1,((ok _ p.head).root i c m).2.1⟩
  side c b hb n y := by
    obtain ⟨d,hd,hm⟩ := offsite c hb n y
    rw [hm]
    have h' := (ok _ (w.inside t m p hb)).tail i c d hd
    exact ⟨h'.1,h'.2.1⟩
  decoder c := by
    rw [Board.top_eq m h c]
    exact ((ok _ p.head).root i c m).2.2.1
  rules c := ok.rules nn p h m c

theorem moving_bound (sh : Shannon H) (nn : 0 ≤ δ) (sp : Spatial H δ w lo hi)
    (p : Fits lo hi (T.rule i) z s) (h : Enabled (T.rule i) s t)
    (m : (T.rule i).moving = true) :
    (∑ a, w.total H (T.rule i).both z ((T.rule i).old a) s) ≤
      (∑ j, w.total H (T.rule i).both (z+offset (T.rule i).dir)
        ((T.rule i).new j) t) + ((T.rule i).span s:ℝ) * (4096*δ) := by
  obtain ⟨left,right⟩ := w.limits t m p
  obtain ⟨a,b⟩ := mem_Icc.mp (w.tape i z s t).old_mem
  have tc' := sp _ _ left (a.trans b) right
  rw [← Tape.sites, (w.tape i z s t).span_eq] at tc'
  have sz := (T.rule i).bound
  have e := (ok.tests nn p h m).R1 sh nn le_rfl tc' (by omega) (by omega)
  simp only [Board.before_eq m,Board.after_eq m h,Board.span_move m] at e
  exact e

theorem bound (sh : Shannon H) (nn : 0 ≤ δ) (sp : Spatial H δ w lo hi)
    (p : Fits lo hi (T.rule i) z s) (h : Enabled (T.rule i) s t) :
    (∑ a, w.total H (T.rule i).both z ((T.rule i).old a) s) ≤
      (∑ j, w.total H (T.rule i).both ((T.rule i).dest z)
        ((T.rule i).new j) t) + ((T.rule i).span s:ℝ) * (4096*δ) := by
  cases m : (T.rule i).moving
  · rw [Rule.span,if_neg (by simp [m]),Rule.dest,if_neg (by simp [m])]
    exact ok.station_bound sh nn sp p m h
  · rw [Rule.dest,if_pos m]
    exact ok.moving_bound sh nn sp p h m

end InBounds
end Amplify.UT
