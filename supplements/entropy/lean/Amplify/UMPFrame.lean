import Amplify.UDomains

/-! Whole-profile bounds from the frame tests. The finite sum need only pay the total defect once per observed variable. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}

variable [Fintype Q] [Fintype A] [Fintype I]
variable {L : Type} [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {v : Values T L} {δ : ℝ}

def allFrames (v : Values T L) := univ.sup (fun z => frames (site v z))

omit [Fintype Q] [Fintype A] [Fintype I] in
theorem frames_le (v : Values T L) (z : Bool) : frames (site v z) ≤ allFrames v :=
  Finset.le_sup (f:=fun z => frames (site v z)) (mem_univ z)

omit [Fintype Q] [Fintype A] [Fintype I] in
theorem allFrames_le (sh : Shannon H) (v : Values T L) :
    H (allFrames v) ≤ frameSum H v := by
  have h := sh.tc_nonneg univ (fun z => frames (site v z))
  rw [tc,sub_nonneg] at h
  exact h.trans (sum_le_sum fun z _ => sub_nonneg.mp
    (sh.tc_nonneg univ (fun c => site v z (.x c))))

theorem key_cost (sh : Shannon H) (h : Laws (bound H δ) v) (k : Key T) :
    condH H (v k) (allFrames v) ≤ δ := by
  obtain ⟨z,u|e⟩ := k
  · have he : site v z u ≤ packet (site v z) :=
      Finset.le_sup (f:=site v z) (mem_univ u)
    exact (sh.cincr he _).trans (sh.charge (h.packets z) (frames_le v z))
  · cases e with
    | d c s =>
      apply sh.charge ((h.bridge z s).1 c)
      apply sup_le
      · exact (Finset.le_sup (f:=fun c => site v z (.x c)) (mem_univ c)).trans (frames_le _ _)
      · exact (Finset.le_sup (f:=fun c => site v (!z) (.x c)) (mem_univ c)).trans (frames_le _ _)
    | t p =>
      obtain ⟨r,c,j⟩ := p
      cases hm : (T.rule r).moving with
      | false => exact sh.charge (h.unused z r c j hm) bot_le
      | true =>
        have he : edge v z (.t (port T r c j)) ≤ center (site v z) (edge v z) r c :=
          le_trans le_sup_left (Finset.le_sup (f:=fun j => edge v z (.t (port T r c j)) ⊔
            if (T.rule r).push then site v z (.w (port T r c j)) else ⊥) (mem_univ j))
        exact (sh.cincr he _).trans (sh.charge (h.root z r c hm).2.1
          (sup_le (frames_le _ _) (frames_le _ _)))

theorem subset_cost (sh : Shannon H) (h : Laws (bound H δ) v) (s : Finset (Key T)) :
    condH H (s.sup v) (allFrames v) ≤ (s.card:ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty => simp [condH]
  | insert k s hk ih =>
    rw [sup_insert,card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact sh.combine (key_cost sh h k) ih

theorem frame_inequality (sh : Shannon H) (v : Values T L) (s : Finset (Key T)) :
    0 ≤ profile H v s ∧ profile H v s ≤ eval (frameRow T) (profile H v) +
      (s.card:ℝ) * eval (defect T) (profile H v) := by
  rw [eval_frame]
  have hc := subset_cost sh (compile_upper v sh).2 s
  have hu := sh.mono (le_sup_left : s.sup v ≤ s.sup v ⊔ allFrames v)
  rw [condH] at hc
  exact ⟨sh.nn _,by unfold profile at *; linarith only [hc,hu,allFrames_le sh v]⟩

end Amplify.U

