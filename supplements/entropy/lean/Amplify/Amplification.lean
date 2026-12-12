import Amplify.Step
import Amplify.Unfold
import Amplify.Entropy

/-! This is the universal direction of the reduction. First, any finite
prefix forces an explicit lower bound on the size of the original frames
in terms of the defect and the initial conditional entropy. This argument
only uses an extension by a finite path for each prefix. -/
noncomputable section
namespace Amplify
variable {Q A L : Type} [SemilatticeSup L] [OrderBot L]

namespace Machine
variable (M : Machine Q A)

def Runs (N : ℕ) := ∀ t < N, M.action (M.run t).guard ≠ none

def head : ℕ → ℤ
  | 0 => 0
  | t+1 =>
    match M.action (M.run t).guard with
    | none => head t
    | some a => head t + offset a.s

theorem step_at {N t : ℕ} (r : M.Runs N) (ht : t < N) :
    ∃ a, M.action (M.run t).guard = some a ∧ M.run (t+1) = (M.run t).move a ∧
      M.head (t+1) = M.head t + offset a.s := by
  cases e : M.action (M.run t).guard with
  | none => exact (r t ht e).elim
  | some a => exact ⟨a, rfl, M.run_step _ _ e, by simp [head,e]⟩

theorem position {N : ℕ} (r : M.Runs N) : Located N (M.head N) (M.run N) := by
  induction N with
  | zero => simp [Located, head, run, start]
  | succ t ih =>
    obtain ⟨a,_,n,e⟩ := M.step_at r (Nat.lt_succ_self t)
    rw [n,e]
    exact (ih fun u hu => r u (Nat.lt_succ_of_lt hu)).move a

theorem runs_inf (d : ¬ M.Stops) (N : ℕ) : M.Runs N :=
  fun t _ e => d ⟨t,e⟩

end Machine

variable {H : L → ℝ} {ε : ℝ} {T : Tape Q A L} {M : Machine Q A} {N : ℕ}

theorem telescope {ε : ℝ} (f : ℕ → ℝ)
    (step : ∀ t < N, 2*f t - 96*((t:ℝ)+2)*ε ≤ f (t+1)) :
    2^N * (f 0 - 288*ε) + 96*((N:ℝ)+3)*ε ≤ f N := by
  induction N with
  | zero => norm_num
  | succ t ih =>
    specialize ih (fun u hu => step u (Nat.lt_succ_of_lt hu))
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih,step t (Nat.lt_succ_self t)]

variable [Fintype Q] [Fintype A]

theorem amplify_path (sh : Shannon H) (nn : 0 ≤ ε) (r : M.Runs N)
    (ok : ∀ t < N, Local M T H ε t) :
    2^N * (T.total H 0 M.start - 288*ε) + 96*((N:ℝ)+3)*ε ≤
      T.total H (M.head N) (M.run N) := by
  apply telescope (N:=N) (ε:=ε) (fun t => T.total H (M.head t) (M.run t))
  intro t ht
  obtain ⟨a,eq,n,e⟩ := M.step_at r ht
  rw [n,e]
  exact (ok t ht).double sh nn (M.position (fun u hu => r u (hu.trans ht))) eq

def frameSum (v : Template Q A L) (h : L → ℝ) :=
  ∑ c : Col, (h (site v false (.frame c)) + h (site v true (.frame c)))

omit [Fintype Q] [Fintype A] in
theorem frame_cap (v : Template Q A L) (sh : Shannon H) (d : Bool) (c : Col) :
    H (site v d (.frame c)) ≤ H (site v false (.frame c)) + H (site v true (.frame c)) := by
  cases d
  · exact le_add_of_nonneg_right (sh.nn _)
  · exact le_add_of_nonneg_left (sh.nn _)

variable {Ω : Type} [Fintype Ω] {v : Template Q A (Obs Ω)} {μ : Law Ω}

theorem prefix_bound (nn : 0 ≤ ε) (r : M.Runs N) (ok : Good M v μ.H ε) :
    2^N * (seed M v μ.H - 288*ε) + 96*((N:ℝ)+3)*ε ≤ frameSum v μ.H := by
  obtain ⟨Γ, fin, ν, T, path, e, cap⟩ := unfold_template v μ ok N
  rw [← e]
  refine (amplify_path ν.shannon nn r path).trans ?_
  apply Finset.sum_le_sum
  intro c _
  have loc := M.position r
  unfold Located at loc
  refine (ν.shannon.cond_le _ _).trans ?_
  rw [cap (M.head N) (by omega) (by omega) c]
  exact frame_cap v μ.shannon _ _

theorem unbounded_contra {d B : ℝ} (ctrl : ∀ n : ℕ, 2^n * d ≤ B) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B / d) (by norm_num : (1:ℝ) < 2)
  exact (not_lt.mpr (ctrl n)) ((div_lt_iff₀ hd).mp hn)

theorem nonhalting_bound (d : ¬ M.Stops) (nn : 0 ≤ ε) (ok : Good M v μ.H ε) :
    seed M v μ.H ≤ 288*ε := by
  apply sub_nonpos.mp
  apply unbounded_contra (B:=frameSum v μ.H)
  intro n
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 96*((n:ℝ)+3)*ε)).trans
    (prefix_bound nn (M.runs_inf d n) ok)

end Amplify
