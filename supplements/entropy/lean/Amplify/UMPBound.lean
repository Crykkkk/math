import Amplify.UMPFrame

/-! Bounds on all coordinates of the two closed cones and compactness of the frame-capped, defect-zero sections. -/
noncomputable section
namespace Amplify.U
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}

variable [Fintype Q] [Fintype A] [Fintype I]
variable {h : Profile (Key T)}

theorem closed_profile_bound (s : Finset (Key T)) {S : Set (Profile (Key T))}
    (base : ∀ a ∈ S, 0 ≤ a s ∧ a s ≤ eval (frameRow T) a + (s.card:ℝ) * eval (defect T) a)
    (m : h ∈ closedCone S) :
    0 ≤ h s ∧ h s ≤ eval (frameRow T) h + (s.card:ℝ) * eval (defect T) h := by
  let B := {a : Profile (Key T) | 0 ≤ a s ∧
    a s ≤ eval (frameRow T) a + (s.card:ℝ) * eval (defect T) a}
  have hB : IsClosed B :=
    (isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_le (continuous_apply s) ((continuous_eval _).add
        (continuous_const.mul (continuous_eval _))))
  refine closure_minimal (s:={a | Hull S a}) ?_ hB m
  intro a ha
  change Hull S a at ha
  change 0 ≤ a s ∧ a s ≤ eval (frameRow T) a + (s.card:ℝ) * eval (defect T) a
  induction ha with
  | zero => simp [eval_on_zero]
  | basic ha => exact base _ ha
  | add _ _ p q =>
    simp only [Pi.add_apply,eval_on_add]
    exact ⟨add_nonneg p.1 q.1,by linarith only [p.2,q.2]⟩
  | scale c hc _ p =>
    simp only [Pi.smul_apply,smul_eq_mul,eval_on_smul]
    exact ⟨mul_nonneg hc p.1,by linarith only [mul_le_mul_of_nonneg_left p.2 hc]⟩

theorem profile_bound (m : h ∈ admissible (Key T)) (s : Finset (Key T)) :
    0 ≤ h s ∧ h s ≤ eval (frameRow T) h + (s.card:ℝ) * eval (defect T) h := by
  rcases m with ma | ⟨K,k,mr⟩
  · apply closed_profile_bound s (S:=entropyRaw (Key T)) _ ma
    rintro _ ⟨X,_,μ,v,rfl⟩
    exact frame_inequality μ.shannon v s
  · apply closed_profile_bound s (S:=rankRaw (Key T) K) _ mr
    rintro _ ⟨V,_,_,_,v,rfl⟩
    exact frame_inequality Rank.shannon v s

theorem capped_compact {S : Set (Profile (Key T))}
    (hs : IsClosed S) (ha : S ⊆ admissible (Key T)) (C : ℝ) :
    IsCompact {g ∈ S | eval (defect T) g = 0 ∧ eval (frameRow T) g ≤ C} := by
  have hc := hs.inter ((isClosed_eq (continuous_eval (defect T)) (continuous_const (y:=(0:ℝ)))).inter
    (isClosed_le (continuous_eval (frameRow T)) (continuous_const (y:=C))))
  apply (isCompact_Icc (a:=(0 : Profile (Key T))) (b:=fun _ => C)).of_isClosed_subset hc
  rintro g ⟨hg,hd,hf⟩
  refine ⟨fun s => (profile_bound (ha hg) s).1, fun s => ?_⟩
  have hb := (profile_bound (ha hg) s).2
  rw [hd,mul_zero,add_zero] at hb
  exact hb.trans hf

theorem entropy_capped_compact (T : Table Q A I) (C : ℝ) :
    IsCompact {g ∈ entropyCone (Key T) | eval (defect T) g = 0 ∧ eval (frameRow T) g ≤ C} :=
  capped_compact isClosed_closure (fun _ h => Or.inl h) C

theorem rank_capped_compact (T : Table Q A I) (k : Type) [Field k] (C : ℝ) :
    IsCompact {g ∈ rankCone (Key T) k | eval (defect T) g = 0 ∧ eval (frameRow T) g ≤ C} :=
  capped_compact isClosed_closure (fun _ h => Or.inr ⟨k,inferInstance,h⟩) C

end Amplify.U

