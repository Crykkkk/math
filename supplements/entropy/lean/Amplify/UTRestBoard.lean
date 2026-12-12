import Amplify.UTBoard

/-! Stationary transport on the actual right stack. Independent source
states may coincide or differ. The same letter list is used in each slot. -/
noncomputable section
namespace Amplify.UT
open Classical Finset
open U (Table Rule Column bound port)
open Fixed.Rect (Reads Delivery Stack Evidence)

variable {Q A I L : Type} {T : Table Q A I} {z lo hi : ℤ} {s t : St A}
    {i : I} {H : L → ℝ} {δ : ℝ} {w : Board T L}
    [SemilatticeSup L] [OrderBot L]

theorem still_top {r : Rule Q A} (fixed : r.moving = false) : r.both = false := by
  simp only [Rule.moving,Bool.or_eq_false_iff] at fixed
  simp [Rule.both,fixed.1]

namespace Board
variable [Fintype Q] [Fintype A] [Fintype I]
variable (w) (i : I) (z : ℤ) (s : St A)

def stationary : Move L (T.rule i).k (T.rule i).l where
  src := (T.rule i).pat.src
  dst := (T.rule i).pat.dst
  src_inj := (T.rule i).pat.src_inj
  src_rot a := (Equiv.addRight ((T.rule i).pat.left a)).bijective
  dst_rot j := (Equiv.addRight ((T.rule i).pat.right j)).bijective
  sites := Icc z (z + (s true).length)
  h := z
  y := z
  oldMem := mem_Icc.mpr ⟨le_rfl,by omega⟩
  newMem := mem_Icc.mpr ⟨le_rfl,by omega⟩
  frame b c := w.u b (.x c)
  packet := w.packets
  old a c := w.u z (.state c ((T.rule i).old a)) ⊔ w.stackEv z c s true
  next j c := w.u z (.state c ((T.rule i).new j)) ⊔ w.stackEv z c s true
  mask c b := if b = z then U.stay (w.u z) i c else U.masks (w.u b) i c true
  guard c := U.guard (w.u z) i c

def rest (c : Col) : Rest L (T.rule i).k (T.rule i).l where
  n := (s true).length
  old a := w.stack z ((T.rule i).pat.src c a) true (s true)
  next j := w.stack z ((T.rule i).pat.dst c j) true (s true)
  state j := w.u z (.state ((T.rule i).pat.dst c j) ((T.rule i).new j))
  guard := U.guard (w.u z) i c
  T j := w.u z (.t (port T i c j))
  P j d := w.u (loc z true d) (.p (port T i c j) true)

theorem station_size : (w.stationary i z s).sites.card = (s true).length+1 := by
  change (Icc z (z+(s true).length)).card = _
  rw [Int.card_Icc]; omega

theorem station_mem (d : ℕ) (hd : d ≤ (s true).length) :
    loc z true d ∈ (w.stationary i z s).sites := by
  simp [stationary,loc,offset,hd]

theorem station_mask (c : Col) (j : Fin (T.rule i).l) (d : ℕ)
    (hd : d < (s true).length) :
    (w.rest i z s c).P j (d+1) ≤ (w.stationary i z s).G c := by
  have ne : loc z true (d+1) ≠ z := by simp [loc,offset]; omega
  have hm := le_sup (f:=(w.stationary i z s).mask c) (w.station_mem i z s (d+1) hd)
  apply le_trans _ hm
  simp only [stationary,if_neg ne,U.masks,rest]
  exact le_sup (f:=fun j => w.u (loc z true (d+1)) (.p (port T i c j) true)) (mem_univ j)

variable {w i z s}
theorem station_cover (fixed : (T.rule i).moving = false)
    (h : Enabled (T.rule i) s t) (c : Col) :
    (w.stationary i z s).guard c ≤ univ.sup ((w.stationary i z s).E c) := by
  have ht := h.top true (.inr rfl)
  simp only [stationary,U.guard,still_top fixed,Bool.false_eq_true,if_false,sup_bot_eq]
  apply sup_mono_on
  intro a _
  refine sup_le_sup le_rfl ?_
  have hl := (w.stack z ((T.rule i).pat.src c a) true (s true)).digit_le
    (Nat.zero_le (s true).length)
  simpa only [stack,loc_zero,← List.head?_eq_getElem?,ht] using hl

end Board

namespace InBounds

variable (ok : InBounds H δ w lo hi)
include ok

omit ok in
theorem station_inside (p : Fits lo hi (T.rule i) z s) {b : ℤ}
    (hb : b ∈ Icc z (z + ((s true).length:ℤ))) : b ∈ Icc lo hi := by
  have hh := p.depths true (.inr rfl) (s true).length le_rfl
  have l := p.head
  simp [loc,offset,mem_Icc] at hh hb l ⊢
  omega

variable [Fintype Q] [Fintype A] [Fintype I]

theorem rest_local (p : Fits lo hi (T.rule i) z s)
    (fixed : (T.rule i).moving = false) (h : Enabled (T.rule i) s t) (c : Col) :
    (w.rest i z s c).Local H δ ((s true).length+1)
      (univ.sup ((w.stationary i z s).E c) ⊔ (w.stationary i z s).G c) := by
  have head := ((ok _ p.head).stationary i c fixed).2.2.2
  have ht := h.top true (.inr rfl)
  have tail (d : ℕ) (hd : d < (s true).length) :=
    ((ok _ (p.depths true (.inr rfl) (d+1) hd)).tail i c true (.inr rfl)).2.2
  constructor
  · exact le_rfl
  · intro a
    exact le_sup_right.trans ((le_sup (f:=(w.stationary i z s).E c) (mem_univ a)).trans le_sup_left)
  · exact (Board.station_cover fixed h c).trans le_sup_left
  · intro j
    have e := le_sup (f:=(w.stationary i z s).mask c) (w.stationary i z s).oldMem
    refine (le_trans ?_ e).trans le_sup_right
    simp only [Board.stationary,if_pos,U.stay,Board.rest]
    exact le_sup (f:=fun j => w.u z (.t (port T i c j))) (mem_univ j)
  · intro j d hd
    exact (w.station_mask i z s c j d hd).trans le_sup_right
  · intro a d hd
    exact ok.stack_bridge p true (.inr rfl) _ d hd
  · intro j
    exact (head j).1
  · intro j
    simp only [Board.rest,Board.stack,loc_zero,← List.head?_eq_getElem?,ht]
    exact (head j).2.1
  · intro _ j
    have e : loc z true 1 = z + offset true := by simp [loc]
    simp only [Board.rest,Board.stack,Rest.edge,loc_zero,e]
    exact (head j).2.2
  · intro j d hd
    exact (tail d hd j).1 _
  · intro j d hd
    have h' : (w.rest i z s c).P j (d+2) =
        w.u (loc z true (d+1)+offset true) (.p (port T i c j) true) :=
      congrArg (fun b => w.u b (.p (port T i c j) true)) (loc_next z true (d+1))
    rw [h']
    exact (tail d (Nat.lt_trans (Nat.lt_succ_self _) hd) j).2

theorem station_local (sp : Spatial H δ w lo hi)
    (p : Fits lo hi (T.rule i) z s)
    (fixed : (T.rule i).moving = false) (h : Enabled (T.rule i) s t) :
    (w.stationary i z s).Local H δ ((s true).length+1) := by
  have subset := fun {b} (hb : b ∈ (w.stationary i z s).sites) => station_inside p hb
  have main (c) := (ok _ p.head).stationary i c fixed
  constructor
  · exact (w.station_size i z s).le
  · exact fun b _ => w.full b
  · have top : z + ((s true).length:ℤ) ≤ hi := (mem_Icc.mp (subset
      (show (z + ((s true).length:ℤ)) ∈ (w.stationary i z s).sites from
        mem_Icc.mpr ⟨by omega,le_rfl⟩))).2
    rw [← w.station_size i z s]
    exact sp _ _ (mem_Icc.mp p.head).1 (by omega) top
  · exact fun b hb => (ok _ (subset hb)).single.1
  · intro a c
    have le (d : ℕ) (hd : d ≤ (s true).length) :
        w.u (loc z true d) (.x c) ≤ (w.stationary i z s).cells c :=
      le_sup (f:=fun b => w.u b (.x c)) (w.station_mem i z s d hd)
    have bg := ok.stack_background p true (.inr rfl) c
    have one := Reads.one (show w.u z (.x c) ≤ (w.stationary i z s).cells c by
      simpa using le 0 (by omega)) ((ok _ p.head).single.2.1 c ((T.rule i).old a))
    have list := (w.stack z c true (s true)).from_frames _ le bg.digit bg.edge
    exact (one.joined list).weaken (by omega)
  · exact Board.station_cover fixed h
  · intro ne; exact (ne rfl).elim
  · intro c
    simp only [Board.stationary,if_pos,sup_idem]
    exact ⟨(main c).1,(main c).2.1⟩
  · intro c b hb n _
    simp only [Board.stationary,if_neg (show b ≠ z from n)]
    have t' := (ok _ (subset hb)).tail i c true (.inr rfl)
    exact ⟨t'.1,t'.2.1⟩
  · intro c
    simp only [Board.stationary,if_pos]
    exact (main c).2.2.1
  · intro c
    exact (ok.rest_local p fixed h c).deliver

theorem station_bound (sh : Shannon H) (nn : 0 ≤ δ) (sp : Spatial H δ w lo hi)
    (p : Fits lo hi (T.rule i) z s)
    (fixed : (T.rule i).moving = false) (h : Enabled (T.rule i) s t) :
    (∑ a, w.total H (T.rule i).both z ((T.rule i).old a) s) ≤
    (∑ j, w.total H (T.rule i).both z ((T.rule i).new j) t) +
      (((s true).length+1 : ℕ):ℝ) * (4096*δ) := by
  have sz := (T.rule i).bound
  have b := (ok.station_local sp p fixed h).R1 sh nn (by omega) (by omega)
  simp only [Board.total,Board.evidence,still_top fixed,Bool.false_eq_true,if_false,
    sup_bot_eq,Board.stackEv,h.stay fixed]
  exact b

end InBounds
end Amplify.UT
