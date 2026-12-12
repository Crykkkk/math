import Amplify.ModelGood

/-!
A halting run always has a finite zero-defect model with positive seed. All
observations are translation invariant, so every joint observation also has
equally sized fibers on its image.
-/
noncomputable section
namespace Amplify
open Classical Obs
namespace Model
variable {Q A : Type}

def bit (τ : Tape Q A) : Vec τ :=
  build fun p s => if p = [] ∧ s = .root then 1 else 0

theorem bit_ne_zero (τ : Tape Q A) : bit τ ≠ 0 := by
  intro h
  have e := congrArg (fun v => get v [] .root) h
  simp [bit, Tape.valid] at e

theorem bit_hidden {τ : Tape Q A} {P : Path → Slot → Prop} (h : P [] .root) :
    Supports P (bit τ) := by
  intro p s n
  have ne : ¬ (p = [] ∧ s = .root) := by
    rintro ⟨rfl,rfl⟩
    exact n h
  simp [bit, ne]

theorem initial_pos (M : Machine Q A) (N : ℕ) :
    0 < seed M (model (tape M N) M) (H (tape M N)) := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro c _
  apply Law.condH_uniform_pos
  intro e
  let τ := tape M N
  let x : Sample τ := fun _ _ => bit τ
  have h : rel (test (U τ M false) M.start.guard c) x 0 := by
    simp only [test, rel_sup, rel_state, rel_digit, x, Pi.zero_apply, sub_zero]
    exact ⟨⟨bit_hidden ⟨rfl,rfl⟩, bit_hidden rfl⟩, bit_hidden rfl⟩
  exact bit_ne_zero τ (rel_frame.mp (le_def.mp e h))

end Model

/-- A finite uniform model with translation-invariant observations. -/
theorem haltingModelUniform {Q A : Type} [Fintype Q] [Fintype A]
    (M : Machine Q A) (hM : M.Stops) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : AddCommGroup Ω) (v : Template Q A (Obs Ω)),
    Good M v (Law.uniform Ω).H 0 ∧ 0 < seed M v (Law.uniform Ω).H ∧
      ∀ l x y d, Obs.rel (v l) (x + d) (y + d) ↔ Obs.rel (v l) x y := by
  obtain ⟨N,done⟩ := hM
  exact ⟨Model.Sample (Model.tape M N), inferInstance, inferInstance,
    Model.model (Model.tape M N) M, Model.good done, Model.initial_pos M N,
    Model.model_stable M⟩

/-- The version that only records the law, without its finite group structure. -/
theorem haltingModel {Q A : Type} [Fintype Q] [Fintype A]
    (M : Machine Q A) (hM : M.Stops) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (v : Template Q A (Obs Ω)),
    Good M v μ.H 0 ∧ 0 < seed M v μ.H := by
  obtain ⟨Ω,f,g,v,good,pos,_⟩ := haltingModelUniform M hM
  exact ⟨Ω,f,Law.uniform Ω,v,good,pos⟩

end Amplify
