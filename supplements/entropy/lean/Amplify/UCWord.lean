import Amplify.UCSource
import Amplify.UCSimulation

/-!
A fixed, fresh, finite two-stack recognizer for each recursively enumerable
word predicate. Each input letter occupies exactly one physical stack cell.
-/
noncomputable section
namespace Amplify.U
open Turing Relation RecBridge

namespace Packet
variable {Q A : Type}

def liftAction (a : Act Q A) : Act (Option Q) A := ⟨some a.q,a.s,a.b⟩

/-- An initial control with no incoming transitions, even off the reachable set. -/
def freshen (M : Machine Q A) : Machine (Option Q) A :=
  ⟨none, fun q t => (M.step (q.getD M.init) t).map liftAction⟩

theorem freshen_fresh (M : Machine Q A) : Fixed.Fresh (freshen M) := by
  rintro ⟨q,t⟩ a h
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact fun e => nomatch e

def forget (M : Machine Q A) (y : Config (Option Q) A) : Config Q A :=
  ⟨y.q.getD M.init,y.stack⟩

theorem freshen_respects (M : Machine Q A) :
    Turing.Respects M.raw (freshen M).raw (fun x y => x = forget M y) := by
  rintro _ y rfl
  have eq : (freshen M).raw y =
      ((M.action (forget M y).guard).map liftAction).map y.move := rfl
  rw [Machine.raw]
  cases e : M.action (forget M y).guard with
  | none =>
    simp only [Option.map_none]
    rw [eq,e]
    rfl
  | some a =>
    simp only [Option.map_some]
    refine ⟨y.move (liftAction a),rfl,TransGen.single ?_⟩
    rw [eq,e]
    rfl

theorem freshen_input (M : Machine Q A) (w : List A) :
    (Turing.eval M.raw (Post.cfg M.init [] w)).Dom ↔
    (Turing.eval (freshen M).raw (Post.cfg (freshen M).init [] w)).Dom := by
  symm
  exact Turing.tr_eval_dom (freshen_respects M) rfl

end Packet

namespace Source
variable {B : Type} [Fintype B] [Primcodable B]

def width (B : Type) [Fintype B] [Primcodable B] : ℕ :=
  Finset.univ.sup (fun b : B => Encodable.encode b)

def single : B ↪ Packet.Block Alphabet (width B) where
  toFun b := ⟨block b, by simp [block,letter], by
    have he : Encodable.encode b ≤ width B :=
      Finset.le_sup (f:=fun b : B => Encodable.encode b) (Finset.mem_univ b)
    simpa [block,letter] using he⟩
  inj' := fun _ _ h => block_inj (congrArg Packet.Block.cells h)

theorem single_expand (w : List B) :
    (w.map single).flatMap Packet.Block.cells = w.flatMap block := by
  rw [List.flatMap_map]
  rfl

end Source

/-- The machine and alphabet are fixed for the entire input language. -/
theorem word_machine {B : Type} [Fintype B] [Primcodable B]
    (D : List B → Prop) (h : REPred D) :
    ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (M : Machine Q A) (enc : B ↪ A),
      Fixed.Fresh M ∧ ∀ w, D w ↔ (Turing.eval M.raw
        (Post.cfg M.init [] (w.reverse.map enc))).Dom := by
  obtain ⟨Q,fin,M,hm⟩ := Source.machine_on_blocks D h
  let k := Source.width B
  let P := Packet.pack M k
  refine ⟨Option (Packet.State Q Alphabet k),Packet.Block Alphabet k,inferInstance,
    inferInstance, Packet.freshen P,Source.single,Packet.freshen_fresh P,fun w => ?_⟩
  rw [← Packet.freshen_input, ← Packet.packed_input, Source.single_expand]
  exact hm w

end Amplify.U
