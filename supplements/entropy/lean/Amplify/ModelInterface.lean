import Amplify.Machine
import Mathlib.Computability.Primrec

/-! A presentation of a family of finite stack machines by primitive recursive
tables. Input-dependent state types are allowed. Codes for letters and states
need not be consecutive. -/
namespace Amplify

abbrev StepIn (α : Type) := α × ℕ × Option ℕ × Option ℕ
abbrev StepOut := Option (ℕ × Bool × ℕ)

structure MachinePresentation {α : Type} [Primcodable α] {Q : α → Type} {A : Type}
    (M : ∀ x, Machine (Q x) A) where
  encodeQ : ∀ x, Q x ↪ ℕ
  encodeA : A ↪ ℕ
  qs : α → List ℕ
  alph : List ℕ
  init : α → ℕ
  step : StepIn α → StepOut
  qs_prim : Primrec qs
  init_prim : Primrec init
  step_prim : Primrec step
  qs_nodup : ∀ x, (qs x).Nodup
  alph_nodup : alph.Nodup
  qs_spec : ∀ x n, n ∈ qs x ↔ ∃ q, encodeQ x q = n
  alph_spec : ∀ n, n ∈ alph ↔ ∃ a, encodeA a = n
  init_spec : ∀ x, init x = encodeQ x (M x).init
  step_spec : ∀ x q (tops : Bool → Option A),
    step (x, encodeQ x q, (tops false).map encodeA, (tops true).map encodeA) =
      ((M x).step q tops).map (fun a => (encodeQ x a.q, a.s, encodeA a.b))

end Amplify
