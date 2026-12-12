import Amplify.UCTree
import Amplify.UExec

/-! Truncated nonhalting executions for the compact-section model. -/
noncomputable section
namespace Amplify.U.Stream

variable {Q A J : Type}

structure Runs (d : Device Q A (J → Bool) J) (v : List (J → Bool)) where
  work : Config Q A → ℕ
  loss : Stacks A → ℕ
  entry (st : Stacks A) :
    work ⟨d.M.init,st⟩ = Function.extend d.pile (mass v) (fun _ => 0) st
  step (x : Config Q A) (a : Act Q A) (h : d.M.action x.guard = some a) :
    work x ≤ 2 * work (x.move a) + loss x.stack
  halt (x : Config Q A) (h : d.M.action x.guard = none) : work x = 0
  finite : {x | work x ≠ 0}.Finite
  total [Fintype Q] (s : Finset (Stacks A)) :
    ∑ st ∈ s, (1+(st false).length+(st true).length) * (∑ q, work ⟨q,st⟩) ≤
      32 * 2^(2*v.length)
  errors (s : Finset (Stacks A)) : ∑ st ∈ s, loss st ≤ 2*2^v.length

end Amplify.U.Stream
