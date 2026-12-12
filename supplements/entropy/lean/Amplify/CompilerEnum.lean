import Amplify.CompilerRaw

/-! Enumerating natural-number guard and command codes is equivalent to
quantifying over their typed counterparts. -/
namespace Amplify.Raw

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

theorem forall_qs (P : ℕ → Prop) :
    (∀ q ∈ p.qs x, P q) ↔ ∀ q, P (p.encodeQ x q) := by
  simp [p.qs_spec]

theorem forall_tops (P : Option ℕ → Prop) :
    (∀ b ∈ tops p.alph, P b) ↔ ∀ b : Option A, P (b.map p.encodeA) := by
  simp [tops, p.alph_spec, Option.forall]

theorem forall_guards (P : RGuard → Prop) :
    (∀ r ∈ guards (p.qs x) (tops p.alph), P r) ↔ ∀ r, P (encodeGuard p x r) := by
  simp only [guards, List.forall_mem_flatMap, List.forall_mem_map, forall_qs p x,
    forall_tops p]
  constructor
  · exact fun h r => h r.1 (r.2 false) (r.2 true)
  · exact fun h q a b => h (q, fun i => if i then b else a)

theorem forall_commands (P : RGuard × RAct → Prop) :
    (∀ cmd ∈ commands p x, P cmd) ↔
      ∀ r a, (M x).action r = some a → P (encodeGuard p x r, encodeAct p x a) := by
  simp only [commands, List.forall_mem_flatMap, List.forall_mem_map, forall_guards p x]
  apply forall_congr'
  intro r
  simp only [encodeGuard, p.step_spec, Machine.action, encodeAct]
  cases (M x).step r.1 r.2 <;> simp

end Amplify.Raw
