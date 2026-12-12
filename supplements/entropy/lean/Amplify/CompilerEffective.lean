import Amplify.CompilerPrim
import Amplify.CompilerSound

/-! A primitive-recursive map to ordinary finite lists of natural numbers,
with simultaneous correctness for arbitrary laws and finite-group witnesses. -/
namespace Amplify

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type}

theorem Raw.code_prim {M : ∀ x, Machine (Q x) A} (p : MachinePresentation M) :
    Primrec (Raw.code p) :=
  Raw.output_prim.comp (Raw.tests_prim p) (Raw.initial_prim.comp p.init_prim)

theorem compile_effective [∀ x, Fintype (Q x)] [Fintype A] {M : ∀ x, Machine (Q x) A}
    (p : MachinePresentation M) :
    ∃ c : α → EncodedInequality, Primrec c ∧ ∀ x,
      (c x).WellFormed ∧ (¬ (M x).Stops → (c x).Valid) ∧
      ((M x).Stops → (c x).BadUniform) :=
  ⟨Raw.code p, Raw.code_prim p, fun x =>
    ⟨Raw.code_wellFormed p x, Raw.code_valid p x, Raw.code_bad p x⟩⟩

end Amplify
