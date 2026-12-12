import Amplify.UTTrace
import Amplify.UMFinite

/-! Lemma 2 in the research manuscript, using the project's natural logarithm
convention. Uniform binary observations acquire a factor log 2. The same
finite integer rows work for both semantics without changing the template. -/
noncomputable section
namespace Amplify.U
open Classical Finset
set_option synthInstance.maxSize 2048
variable {Q A I : Type} [Fintype Q] [Fintype A] [Fintype I]

def Sound (T : Table Q A I) (h : Profile (Key T)) : Prop :=
  0 ≤ eval (defect T) h ∧ 0 ≤ eval (frameRow T) h ∧
  ∀ N, Nonempty (Trace T (eval (defect T) h) (eval (frameRow T) h)
    (fun q => eval (readRow T q) h) N)

variable {T : Table Q A I}

theorem entropy_sound {X : Type} [Fintype X] (μ : Law X) (v : Values T (Obs X)) :
    Sound T (profile μ.H v) := by
  obtain ⟨p,h⟩ := compile_upper v μ.shannon
  refine ⟨p,?_,?_⟩
  · rw [eval_frame]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => μ.shannon.nn _
  · simpa only [eval_frame,eval_read] using entropy_trace p h

theorem rank_sound {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (v : Values T (Submodule K V)) : Sound T (profile Rank.H v) := by
  obtain ⟨p,h⟩ := compile_upper v Rank.shannon
  refine ⟨p,?_,?_⟩
  · rw [eval_frame]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Rank.shannon.nn _
  · simpa only [eval_frame,eval_read] using rank_trace p h

def Realized (R : Routes T) (h : Profile (Key T)) (a : ℝ) : Prop :=
  eval (defect T) h = 0 ∧
  (∀ q, eval (readRow T q) h = 3 * (R.count q : ℝ) * a) ∧
  eval (frameRow T) h = 6 * (Fintype.card R.Index : ℝ) * a

/-- Same signed rows, every finite law, every finite-dimensional arrangement
over any field, and simultaneous realization of every finite routing. -/
theorem lemma2 (T : Table Q A I) :
    (∀ {X : Type} [Fintype X] (μ : Law X) (v : Values T (Obs X)),
      Sound T (profile μ.H v)) ∧
    (∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (v : Values T (Submodule K V)), Sound T (profile Rank.H v)) ∧
    (∀ R : Routes T,
      (∀ k, R.binary k = Obs.read (R.linear (ZMod 2) k)) ∧
      Realized R (profile (Law.uniform R.Binary).H R.binary) (Real.log 2) ∧
      ∀ (K : Type) [Field K], Realized R (profile Rank.H (R.values K)) 1) := by
  refine ⟨fun μ v => entropy_sound μ v,fun v => rank_sound v,
    fun R => ⟨R.binary_linear,R.binary_model,?_⟩⟩
  intro K inst
  simpa only [Realized,mul_one] using R.rank_model K

end Amplify.U
