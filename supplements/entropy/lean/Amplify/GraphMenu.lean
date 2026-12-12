import Amplify.GraphHolder

/-! A menu of four fixed block counts, with exponents as the only inputs.
No balance or decidability hypothesis is required here. -/
noncomputable section
namespace Amplify.Graph
open Classical CQ

structure Menu (ι : Type) where
  M : List (Finset ι)
  k : ℕ
  pos : 0 < k
  A : Plan ι
  B : Plan ι
  C : Plan ι
  a : allowed M A
  b : allowed M B
  c : allowed M C
  ka : rows A = k
  kb : rows B = k
  kc : rows C = k

namespace Menu
variable {ι Ω D : Type} (g : Menu ι)

def gap [Fintype Ω] (μ : Law Ω) (v : ι → Obs Ω) (m n : ℕ) : ℝ :=
  m * form μ v g.A + form μ v g.B + n * form μ v g.C

def Valid (m n : ℕ) :=
  ∀ {X : Type} [Fintype X] (μ : Law X) (v : ι → Obs X), 0 ≤ g.gap μ v m n

def Bad (m n : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : AddCommGroup X) (v : ι → Obs X),
    (∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y) ∧
      g.gap (Law.uniform X) v m n < 0

variable [Fintype ι] [Fintype D] (db : DB ι D) {m n : ℕ}

def left := base db g.M ^ g.k
def first := run db g.M g.A
def second := run db g.M g.B
def third := run db g.M g.C

theorem local_count (h : g.Valid m n) :
    Cmp m n (g.left db) (g.first db) (g.second db) (g.third db) := by
  by_cases hz : base db g.M = 0
  · rw [left,hz,Nat.zero_pow g.pos]
    exact cmp_zero _ _ _ _ _
  have h0 := Nat.pos_of_ne_zero hz
  obtain ⟨ha,ea⟩ := run_bound db g.M h0 g.A g.a
  obtain ⟨hb,eb⟩ := run_bound db g.M h0 g.B g.b
  obtain ⟨hc,ec⟩ := run_bound db g.M h0 g.C g.c
  rw [g.ka] at ea
  rw [g.kb] at eb
  rw [g.kc] at ec
  have hL : 0 < g.left db := Nat.pow_pos h0
  apply (cmp_log hL ha hb hc).mpr
  rw [left,Nat.cast_pow,Real.log_pow]
  have hv := h (normal (block db g.M) h0) (coord D)
  unfold gap at hv
  linarith only [hv,eb,mul_le_mul_of_nonneg_left ea (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left ec (Nat.cast_nonneg (α:=ℝ) n)]

/-- All four entries are summed over one index set. Each summand may be
a completely different weighted database on the common finite domain. -/
theorem sum_count {T : Type} [Fintype T] (d : T → DB ι D)
    (hm : 0 < m) (hn : 0 < n) (h : g.Valid m n) :
    Cmp m n (count fun t => g.left (d t)) (count fun t => g.first (d t))
      (count fun t => g.second (d t)) (count fun t => g.third (d t)) :=
  holder hm hn fun t => g.local_count (d t) h

theorem exact_count [Fintype Ω] [AddCommGroup Ω] (v : ι → Obs Ω)
    (hr : ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y) :
    Cmp m n (g.left (imageDB v)) (g.first (imageDB v)) (g.second (imageDB v))
      (g.third (imageDB v)) ↔ 0 ≤ g.gap (Law.uniform Ω) v m n := by
  obtain ⟨ha,ea⟩ := run_exact g.M v hr g.A
  obtain ⟨hb,eb⟩ := run_exact g.M v hr g.B
  obtain ⟨hc,ec⟩ := run_exact g.M v hr g.C
  have hL : 0 < g.left (imageDB v) := Nat.pow_pos (image_pos _ _)
  unfold first second third
  rw [cmp_log hL ha hb hc,ea,eb,ec,left,Nat.cast_pow,Real.log_pow,g.ka,g.kb,g.kc,gap]
  constructor <;> intro h <;> linarith only [h]

theorem bad_set (h : g.Bad m n) :
    ∃ (D : Type) (_ : Fintype D) (d : DB ι D), IsSet d ∧ 0 < g.left d ∧
      0 < g.first d ∧ 0 < g.second d ∧ 0 < g.third d ∧
      ∀ r : ℕ, 0 < r → ¬ Cmp m n (r * g.left d) (r * g.first d)
        (r * g.second d) (r * g.third d) := by
  obtain ⟨X,fin,grp,v,hr,hg⟩ := h
  exact ⟨_,_,imageDB v,isSet_image v,Nat.pow_pos (image_pos _ _),(run_exact g.M v hr _).1,
    (run_exact g.M v hr _).1,(run_exact g.M v hr _).1,
    fun r rpos he => hg.not_ge ((g.exact_count v hr).mp ((cmp_scale rpos).mp he))⟩

end Menu
end Amplify.Graph
