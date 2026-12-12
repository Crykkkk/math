import Amplify.UCRational

/-!
Uniform compilation of a family of c.e. inputs. The map from the input
index to the mark index is primitive recursive and injective, even when
different indices describe the same family of rays.
-/
noncomputable section
namespace Amplify.U.Select
open Nat.Partrec (Code)
open Cert

variable {d : ℕ}

namespace Cert

/-- Specialization of a fixed interpreter to its first numerical input. -/
def specialize (c : Code) (n : ℕ) : ℕ := Encodable.encode (c.curry n)

theorem specialize_pr (c : Code) : Primrec (specialize c) :=
  Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)

theorem specialize_inj (c : Code) : Function.Injective (specialize c) := by
  intro a b h
  exact (Code.curry_inj (Encodable.encode_injective h)).2

theorem specialize_accepts (c : Code) (n : ℕ) (x : RatCode d) :
    accepts (specialize c n) x ↔ (c.eval (serial (n,x))).Dom := by
  simp only [accepts,specialize,program,Denumerable.ofNat_encode,Code.eval_curry]
  rfl

/-- A partial program may output a rational vector code at any natural stage.
Outputs outside the coding range contribute no points. -/
def lists (e : ℕ) (x : RatCode d) : Prop := ∃ n, serial x ∈ (program e).eval n

theorem lists_re (d : ℕ) : REPred fun z : ℕ × RatCode d => lists z.1 z.2 := by
  let check := fun z : (ℕ × RatCode d) × ℕ × ℕ =>
    Code.evaln z.2.2 (program z.1.1) z.2.1 = some (serial z.1.2)
  have hp : PrimrecPred check :=
    Primrec.eq.comp
      (Code.primrec_evaln.comp
        (((Primrec.snd.comp Primrec.snd).pair
          ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst))).pair
           (Primrec.fst.comp Primrec.snd)))
      (Primrec.option_some.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)))
  refine (exists_re hp).of_eq ?_
  intro z
  constructor
  · rintro ⟨⟨n,k⟩,hk⟩
    exact ⟨n,Code.evaln_sound (k:=k) hk⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hn
    exact ⟨(n,k),hk⟩

end Cert

/-- A single index transformer works simultaneously for the whole family,
with no choice of a different compiler for different parameter values. -/
theorem universal_indices (P : ℕ → RatCode d → Prop)
    (hp : REPred fun z : ℕ × RatCode d => P z.1 z.2) :
    ∃ i : ℕ → ℕ, Primrec i ∧ Function.Injective i ∧
      ∀ n, (∀ x, accepts (i n) x ↔ P n x) ∧
        Hull (target (universalLanguage d) (i n)) = Hull (ratVector '' {x | P n x}) ∧
        ∀ x, P n x → ∃ y : Fin d → ℝ, y ∈ target (universalLanguage d) (i n) ∧
          ∃ c : ℝ, 0 < c ∧ y = c • ratVector x := by
  obtain ⟨e,he⟩ := indexAux _ hp
  let c := program e
  refine ⟨specialize c,specialize_pr c,specialize_inj c,fun n => ?_⟩
  have h (x : RatCode d) : accepts (specialize c n) x ↔ P n x :=
    (specialize_accepts c n x).trans (he (n,x))
  refine ⟨h,?_,fun x hx => universal_ray_at _ _ ((h x).mpr hx)⟩
  rw [universal_hull_at, show accepts (d:=d) (specialize c n) = P n from
    funext fun x => propext (h x)]

/-- Uniform, injective conversion of arbitrary enumeration program indices. -/
theorem universal_listing (d : ℕ) :
    ∃ i : ℕ → ℕ, Primrec i ∧ Function.Injective i ∧
      ∀ e, (∀ x : RatCode d, accepts (i e) x ↔ lists e x) ∧
        Hull (target (universalLanguage d) (i e)) =
          Hull (ratVector '' {x : RatCode d | lists e x}) ∧
        ∀ x : RatCode d, lists e x →
          ∃ y : Fin d → ℝ, y ∈ target (universalLanguage d) (i e) ∧
            ∃ c : ℝ, 0 < c ∧ y = c • ratVector x :=
  universal_indices lists (lists_re d)

end Amplify.U.Select
