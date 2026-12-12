import Amplify.UTCompact

/-! Closed-cone version of the forward half of Lemma 2. This applies
unchanged to mixed entropy and rank generators and to any fixed field. -/
noncomputable section
namespace Amplify.U
open Classical
set_option synthInstance.maxSize 2048
variable {Q A I : Type} [Fintype Q] [Fintype A] [Fintype I]

theorem Sound.isClosed (T : Table Q A I) : IsClosed {h | Sound T h} := by
  let C := fun N => {h : Profile (Key T) | 0 ≤ eval (frameRow T) h ∧
    Nonempty (Trace T (eval (defect T) h) (eval (frameRow T) h)
      (fun q => eval (readRow T q) h) N)}
  have hc : ∀ N, IsClosed (C N) := fun N => Trace.isClosed_exists T N
    (continuous_eval (defect T)) (continuous_eval (frameRow T))
    (fun q => continuous_eval (readRow T q))
  have eq : {h | Sound T h} = {h | 0 ≤ eval (defect T) h} ∩ ⋂ N, C N := by
    ext h
    rw [Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun p => ⟨p.1,fun N => ⟨p.2.1,p.2.2 N⟩⟩,
      fun p => ⟨p.1,(p.2 0).1,fun N => (p.2 N).2⟩⟩
  rw [eq]
  exact (isClosed_le continuous_const (continuous_eval (defect T))).inter (isClosed_iInter hc)

variable {T : Table Q A I}

theorem Sound.closed_hull {S : Set (Profile (Key T))} (ok : ∀ g ∈ S, Sound T g)
    {h} (m : h ∈ closure {g | Hull S g}) : Sound T h :=
  closure_minimal (fun _ m => Sound.hull ok m) (Sound.isClosed T) m

end Amplify.U
