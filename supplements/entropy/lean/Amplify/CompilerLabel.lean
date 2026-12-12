import Amplify.CompilerData

/-! Injectivity of the raw coordinate numbering. Numbered observations are
extended to unused coordinates by a fixed valid coordinate. -/
namespace Amplify.Raw

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

private theorem option_letter_eq (a b : Option A) :
    a.map p.encodeA = b.map p.encodeA ↔ a = b := by
  cases a <;> cases b <;> simp

theorem encodeGuard_injective : Function.Injective (encodeGuard p x) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ he
  simp [encodeGuard, option_letter_eq p] at he
  exact Prod.ext he.1 (funext fun i => by cases i; exact he.2.1; exact he.2.2)

private theorem key_eq (z z' : Bool) (j j' : Col) (t t' : ℕ) (i i' : Bool) (r r' : RGuard) :
    key z j t i r = key z' j' t' i' r' ↔
      z = z' ∧ j = j' ∧ t = t' ∧ i = i' ∧ r = r' := by
  exact Encodable.encode_injective.eq_iff.trans (by simp)

set_option maxHeartbeats 1200000 in
theorem encodeLabel_injective : Function.Injective (encodeLabel p x) := by
  rintro ⟨z, l | r⟩ ⟨z', l' | r'⟩
  all_goals first | cases l | cases r
  all_goals first | cases l' | cases r'
  all_goals simp [encodeLabel, frame, state, digit, aux, w, mask, bridge, central, key_eq,
    option_letter_eq p, (encodeGuard_injective p x).eq_iff, and_assoc, and_comm, and_left_comm]

theorem extend_stable {Ω : Type} [AddCommGroup Ω]
    (v : Label (Q x) A → Obs Ω)
    (h : ∀ i a b d, Obs.rel (v i) (a+d) (b+d) ↔ Obs.rel (v i) a b) :
    ∃ w : ℕ → Obs Ω, w ∘ encodeLabel p x = v ∧
      ∀ i a b d, Obs.rel (w i) (a+d) (b+d) ↔ Obs.rel (w i) a b := by
  letI : Nonempty (Label (Q x) A) := ⟨(false,.inl (.frame 0))⟩
  refine ⟨v ∘ Function.invFun (encodeLabel p x), ?_, fun _ => h _⟩
  funext i
  exact congrArg v (Function.leftInverse_invFun (encodeLabel_injective p x) i)

end Amplify.Raw
