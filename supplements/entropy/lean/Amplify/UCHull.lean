import Amplify.UCUniversal

/-!
The hull here is the finite conic hull. Neither inclusion takes a closure.
Every coded vector has a tagged word and all words at the tag decode to
positive multiples of vectors accepted by the same program.
-/
noncomputable section
namespace Amplify.U.Select
open Cert

variable {d : ℕ}

theorem mark_unique {i n : ℕ} (h : (mark n:ℝ) = (mark i:ℝ)) : n = i := by
  by_contra hne
  have e := mark_gap hne
  rw [h,sub_self] at e
  nlinarith [sq_pos_of_pos (mark_pos i)]

private theorem hull_induct {S T : Set (Fin d → ℝ)}
    (h : ∀ y ∈ S, Hull T y) {y} (hy : Hull S y) : Hull T y := by
  induction hy with
  | zero => exact .zero
  | basic h' => exact h _ h'
  | add _ _ hu hv => exact .add hu hv
  | scale c hc _ hu => exact .scale c hc hu

theorem universal_hull_at (i : ℕ) :
    Hull (target (universalLanguage d) i) =
      Hull (ratVector '' {x : RatCode d | accepts i x}) := by
  funext y
  apply propext
  constructor
  · apply hull_induct
    rintro _ ⟨w,⟨n,x,hv,hx⟩,hw,rfl⟩
    have e := mark_unique ((valid_marks hv).1.symm.trans hw)
    subst n
    rw [valid_decode hv]
    exact .scale _ (factor_pos x _).le (.basic ⟨x,hx,rfl⟩)
  · apply hull_induct
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hv⟩ := valid_exists i x
    have hb : Hull (target (universalLanguage d) i) (factor x w.length • ratVector x) :=
      .basic ⟨w,⟨i,x,hv,hx⟩,(valid_marks hv).1,(valid_decode hv).symm⟩
    have hp := factor_pos x w.length
    simpa [smul_smul,hp.ne'] using
      (Hull.scale _ (inv_pos.mpr hp).le hb)

theorem universal_hull (P : RatCode d → Prop) (h : REPred P) :
    ∃ i, Hull (target (universalLanguage d) i) = Hull (ratVector '' {x | P x}) := by
  obtain ⟨i,hi⟩ := Cert.index P h
  refine ⟨i,?_⟩
  rw [universal_hull_at, show accepts (d:=d) i = P from funext fun x => propext (hi x)]

/-- One fixed finite recognizer serves all programs and rational codes in dimension d. -/
theorem universal_machine (d : ℕ) :
    ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (M : Machine Q A)
      (enc : Letter (Fin d) ↪ A),
      Fixed.Fresh M ∧ ∀ w, universalLanguage d w ↔
        (Turing.eval M.raw (Post.cfg M.init [] (w.reverse.map enc))).Dom :=
  word_machine (universalLanguage d) (universal_re d)

end Amplify.U.Select
