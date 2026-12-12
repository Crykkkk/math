import Amplify.UTBoard
import Amplify.UMap
import Amplify.RankChain

/-! A common interface for the adjacent-copy Markov extension and the
amalgamated subspace chain. The interval identity, not a global estimate
depending on the full horizon, supplies the spatial budget. -/
noncomputable section
namespace Amplify.UT
open Classical Finset
open U (Table Rule Column bound port JoinMap Values Laws)

variable {L W : Type} [SemilatticeSup L] [OrderBot L] [SemilatticeSup W] [OrderBot W]
    {H : L → ℝ} {G : W → ℝ} {u : Bool → L} {lo hi : ℤ}
    {Q A I : Type} [Fintype Q] [Fintype A] [Fintype I]
    {T : Table Q A I} {v : Values T L}

structure Copy (H : L → ℝ) (G : W → ℝ) (u : Bool → L) (lo hi : ℤ) where
  ev : ℤ → JoinMap L W
  pres : ∀ z, lo ≤ z → z ≤ hi → ∀ a, G ((ev z).f a) = H a
  agree : ∀ z, lo ≤ z → z < hi → ∀ a ≤ u (parity (z+1)), (ev z).f a = (ev (z+1)).f a
  interval : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi →
    tc G (Icc a b) (fun z => (ev z).f (u (parity z))) =
      (((Icc a b).card:ℝ) - 1) * mi H (u false) (u true)

def ofLaw {X : Type} [Fintype X] {μ : Law X} {u : Bool → Obs X}
    (C : Chain μ u lo hi) : Copy μ.H C.law.H u lo hi where
  ev z := U.pull (C.ev z)
  pres := C.H_ev
  agree := C.next_le
  interval := C.interval

def ofRank {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {u : Bool → Submodule K V} (C : Rank.Chain u lo hi) :
    Copy Rank.H (Rank.H (K:=K) (V:=C.Γ)) u lo hi where
  ev z := ⟨Rank.pull (C.ev z),Rank.pull_sup (C.ev z),Rank.pull_bot (C.ev z)⟩
  pres := C.H_ev
  agree := C.next_le
  interval := C.interval

theorem pre_eq (g : JoinMap L W) (pr : ∀ x, G (g.f x) = H x) (δ : ℝ) :
    g.pre (bound G δ) = bound H δ := by
  unfold JoinMap.pre U.bound
  simp only [condH,mi,tc,← g.join,← g.pair,pr]

def packets (v : Values T L) (z : Bool) := U.packet (U.site v z)

/-- Both copies of a directed edge must come from the same two-site
experiment. The representative of the undirected edge is its left site. -/
def left (z : ℤ) (d : Bool) : ℤ := if d then z else z-1

namespace Copy
variable (C : Copy H G (packets v) lo hi)

def board : Board T W where
  u z := (C.ev z).f ∘ U.site v (parity z)
  e z d := (C.ev (left z d)).f ∘ U.edge v (parity z)

theorem board_packet :
    C.board.packets = (fun z => (C.ev z).f (packets v (parity z))) := by
  funext z
  exact ((C.ev z).join univ (U.site v (parity z))).symm

theorem board_succ (z : ℤ) (h₀ : lo ≤ z) (h₁ : z < hi) :
    C.board.u (z+1) = (C.ev z).f ∘ U.site v (parity (z+1)) := by
  funext k
  exact (C.agree z h₀ h₁ _ (le_sup (f:=U.site v (parity (z+1))) (mem_univ k))).symm

theorem board_pair (z : ℤ) (h₀ : lo < z) (h₁ : z < hi) (i : Bool) :
    ∃ g : JoinMap L W,
      (∀ δ, g.pre (bound G δ) = bound H δ) ∧
      C.board.u z = g.f ∘ U.site v (parity z) ∧
      C.board.u (z+offset i) = g.f ∘ U.site v (!(parity z)) ∧
      C.board.e z i = g.f ∘ U.edge v (parity z) ∧
      C.board.e (z+offset i) (!i) = g.f ∘ U.edge v (!(parity z)) := by
  have he : left (z+offset i) (!i) = left z i := by
    cases i <;> simp [left,offset]
    omega
  have hl : lo ≤ left z i := by cases i <;> simp [left] <;> omega
  have hh : left z i ≤ hi := by cases i <;> simp [left] <;> omega
  refine ⟨C.ev (left z i),pre_eq _ (C.pres _ hl hh),?_,?_,rfl,?_⟩
  · cases i
    · simpa [left] using C.board_succ (z-1) (by omega) (by omega)
    · rfl
  · rw [← parity_offset z i]
    cases i
    · rfl
    · exact C.board_succ z h₀.le h₁
  · simp only [board,he,parity_offset]

theorem board_at {δ : ℝ} (ok : Laws (bound H δ) v)
    (z : ℤ) (h₀ : lo < z) (h₁ : z < hi) : At (bound G δ) C.board z := by
  constructor
  · apply ((C.ev z).single (bound G δ) (U.site v (parity z))).mp
    rw [pre_eq _ (C.pres z h₀.le h₁.le)]
    exact ok.single _
  · intro i
    obtain ⟨g,pre,u,v,e,_⟩ := C.board_pair z h₀ h₁ i
    rw [u,v,e,← g.bridge,pre]
    exact ok.bridge _ _
  · intro i c
    obtain ⟨g,pre,u,v,e,f⟩ := C.board_pair z h₀ h₁ (T.rule i).dir
    rw [u,v,e,f,← g.root,pre]
    exact ok.root _ _ _
  · intro i c
    obtain ⟨g,pre,u,v,e,_⟩ := C.board_pair z h₀ h₁ (!(T.rule i).dir)
    rw [u,v,e,← g.push,pre]
    exact ok.push _ _ _
  · intro i c
    obtain ⟨g,pre,u,v,e,_⟩ := C.board_pair z h₀ h₁ true
    rw [u,v,e,← g.stationary,pre]
    exact ok.stationary _ _ _
  · intro i c d
    obtain ⟨g,pre,u,v,e,_⟩ := C.board_pair z h₀ h₁ d
    rw [u,v,e,← g.tail,pre]
    exact ok.tail _ _ _ _

theorem spatial {a b : ℤ} {δ : ℝ} (sh : Shannon H) (ok : Laws (bound H δ) v)
    (hl : lo ≤ a) (hr : b ≤ hi) : Spatial G δ C.board a b := by
  intro x y hx h hy
  rw [C.board_packet,C.interval x y (hl.trans hx) h (hy.trans hr)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sh.mi_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left ok.indep (Nat.cast_nonneg _))

theorem inBounds {a b : ℤ} {δ : ℝ} (ok : Laws (bound H δ) v)
    (hl : lo < a) (hr : b < hi) : InBounds G δ C.board a b :=
  fun z hz => C.board_at ok z (hl.trans_le (mem_Icc.mp hz).1) (lt_of_le_of_lt (mem_Icc.mp hz).2 hr)

theorem board_read (q : Q) (hl : lo ≤ 0) (hr : 0 ≤ hi) :
    C.board.total G false 0 q (fun _ => []) = U.read H v q := by
  apply sum_congr rfl
  intro c _
  have he := C.pres 0 hl hr
  have hp : parity 0 = false := by decide
  simp only [Board.evidence,Bool.false_eq_true,if_false,sup_bot_eq,
    C.board.empty 0 c (fun _ => []) true rfl]
  simp only [board,Function.comp_apply,hp,condH,
    ← (C.ev 0).pair,he]

theorem cap (sh : Shannon H) (sg : Shannon G) (b : Bool) (z : ℤ) (q : Q) (st : St A)
    (hl : lo ≤ z) (hr : z ≤ hi) :
    0 ≤ C.board.total G b z q st ∧ C.board.total G b z q st ≤ U.frameSum H v := by
  refine ⟨sum_nonneg (fun c _ => sg.condH_nonneg _ _),?_⟩
  have h (c : Col) : condH G (C.board.u z (.x c)) (C.board.evidence b z q st c) ≤
      H (U.site v (parity z) (.x c)) := (sg.cond_le _ _).trans_eq (C.pres z hl hr _)
  refine (sum_le_sum (s:=univ) (fun c _ => h c)).trans ?_
  exact single_le_sum (f:=fun p => ∑ c, H (U.site v p (.x c)))
    (fun p _ => sum_nonneg (fun c _ => sh.nn _)) (mem_univ (parity z))

end Copy
end Amplify.UT
