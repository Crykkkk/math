import Amplify.Template
import Mathlib.Computability.PostTuringMachine

/-!
Simulation of Mathlib's ordinary Post-Turing machines.

A normal state stores the current head symbol. A move costs one stack step.
A write first moves right while storing the new symbol, then returns left in
one intermediate state. On a fixed finite input the machine loads the tail
into its right stack before the first simulated instruction.
-/
namespace Amplify
open Turing Relation

namespace Machine

variable {Q A : Type}

def raw (M : Machine Q A) (c : Config Q A) : Option (Config Q A) :=
  (M.action c.guard).map c.move

theorem reaches_run (M : Machine Q A) (n : ℕ) :
    Turing.Reaches M.raw M.start (M.run n) := by
  induction n with
  | zero => exact ReflTransGen.refl
  | succ n ih =>
    cases e : M.action (M.run n).guard with
    | none => simpa only [run, e] using ih
    | some a =>
      rw [M.run_step n a e]
      exact ih.tail (show M.raw (M.run n) = some ((M.run n).move a) by simp [raw,e])

theorem run_of_reaches (M : Machine Q A) {c : Config Q A}
    (h : Turing.Reaches M.raw M.start c) : ∃ n, M.run n = c := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @tail b d _ hd ih =>
    obtain ⟨n,rfl⟩ := ih
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨n+1,M.run_step n a e⟩

theorem stops_dom (M : Machine Q A) :
    M.Stops ↔ (Turing.eval M.raw M.start).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨M.run n, mem_eval.mpr ⟨M.reaches_run n, by simp [raw,hn]⟩⟩
  · rintro ⟨c,hc⟩
    obtain ⟨hr,hh⟩ := mem_eval.mp hc
    obtain ⟨n,rfl⟩ := M.run_of_reaches hr
    exact ⟨n,Option.map_eq_none_iff.mp hh⟩

end Machine

namespace Post
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

inductive State (Γ Λ : Type) (n : ℕ) where
  | normal (q : Λ) (head : Γ)
  | back (q : Λ) (head : Γ)
  | load (k : Fin n)
  deriving Fintype

abbrev Control (Γ Λ : Type) (w : List Γ) := State Γ Λ w.tail.length

def boot (w : List Γ) : (k : ℕ) → k ≤ w.tail.length → Control Γ Λ w
  | 0, _ => .normal default w.headI
  | n+1, h => .load ⟨n,h⟩

def instr (P : TM0.Machine Γ Λ) (w : List Γ) :
    Control Γ Λ w → (Bool → Option Γ) → Option (Act (Control Γ Λ w) Γ)
  | .normal q x, top =>
    match P q x with
    | none => none
    | some (q',.move .left) => some ⟨.normal q' ((top false).getD default),false,x⟩
    | some (q',.move .right) => some ⟨.normal q' ((top true).getD default),true,x⟩
    | some (q',.write b) => some ⟨.back q' ((top true).getD default),true,b⟩
  | .back q x, top => some ⟨.normal q ((top false).getD default),false,x⟩
  | .load k, _ => some ⟨boot w k.val k.isLt.le,false,w.tail[k]⟩

end Post

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

def modelTM0 (P : TM0.Machine Γ Λ) (w : List Γ) : Machine (Post.Control Γ Λ w) Γ :=
  ⟨Post.boot w w.tail.length le_rfl, Post.instr P w⟩

namespace Post

def stack (L R : List Γ) (i : Bool) := if i then R else L

def cfg {Q : Type} (q : Q) (L R : List Γ) : Config Q Γ := ⟨q, stack L R⟩

omit [Inhabited Γ] in
theorem go_right {Q : Type} {M : Machine Q Γ} {q q' : Q} {L R : List Γ} {b : Γ}
    (h : M.action (cfg q L R).guard = some ⟨q',true,b⟩) :
    M.raw (cfg q L R) = some (cfg q' (b::L) R.tail) := by
  rw [Machine.raw,h]
  simp only [Option.map_some, cfg, Config.move, Option.some.injEq, Config.mk.injEq,
    true_and]
  funext i
  cases i <;> rfl

omit [Inhabited Γ] in
theorem go_left {Q : Type} {M : Machine Q Γ} {q q' : Q} {L R : List Γ} {b : Γ}
    (h : M.action (cfg q L R).guard = some ⟨q',false,b⟩) :
    M.raw (cfg q L R) = some (cfg q' L.tail (b::R)) := by
  rw [Machine.raw,h]
  simp only [Option.map_some, cfg, Config.move, Option.some.injEq, Config.mk.injEq,
    true_and]
  funext i
  cases i <;> rfl

theorem scan (L : List Γ) : L.head?.getD default = L.headI := by cases L <;> rfl

def represents (w : List Γ) (source : TM0.Cfg Γ Λ)
    (target : Config (Control Γ Λ w) Γ) : Prop :=
  ∃ (q : Λ) (x : Γ) (L R : List Γ),
    source = ⟨q,⟨x,ListBlank.mk L,ListBlank.mk R⟩⟩ ∧ target = cfg (.normal q x) L R

theorem respects (P : TM0.Machine Γ Λ) (w : List Γ) :
    Turing.Respects (TM0.step P) (modelTM0 P w).raw (represents w) := by
  rintro _ _ ⟨q,x,L,R,rfl,rfl⟩
  cases h : P q x with
  | none =>
    simp [TM0.step, h, Machine.raw, Machine.action, Config.guard, cfg, modelTM0, instr]
  | some step =>
    rcases step with ⟨q',stmt⟩
    cases stmt with
    | move dir =>
      cases dir with
      | left =>
        simp only [TM0.step, h, Option.map_some]
        refine ⟨cfg (.normal q' L.headI) L.tail (x::R),
          ⟨q',L.headI,L.tail,x::R,rfl,rfl⟩, TransGen.single ?_⟩
        apply go_left
        simp [Machine.action, Config.guard, Config.top, cfg, stack, modelTM0, instr, h, scan]
      | right =>
        simp only [TM0.step, h, Option.map_some]
        refine ⟨cfg (.normal q' R.headI) (x::L) R.tail,
          ⟨q',R.headI,x::L,R.tail,rfl,rfl⟩, TransGen.single ?_⟩
        apply go_right
        simp [Machine.action, Config.guard, Config.top, cfg, stack, modelTM0, instr, h, scan]
    | write b =>
      simp only [TM0.step, h, Option.map_some]
      let mid : Config (Control Γ Λ w) Γ := cfg (.back q' R.headI) (b::L) R.tail
      let out : Config (Control Γ Λ w) Γ := cfg (.normal q' b) L (R.headI::R.tail)
      refine ⟨out, ⟨q',b,L,R.headI::R.tail,?_,rfl⟩,
        TransGen.tail (b := mid) (TransGen.single ?_) ?_⟩
      · have e : ListBlank.mk (R.headI :: R.tail) = ListBlank.mk R :=
          ListBlank.cons_head_tail (ListBlank.mk R)
        rw [e]
        rfl
      · apply go_right
        simp [Machine.action, Config.guard, Config.top, cfg, stack, modelTM0, instr, h, scan]
      · exact go_left (M := modelTM0 P w) (q := .back q' R.headI)
          (q' := .normal q' b) (L := b::L) (R := R.tail) (b := R.headI) rfl

theorem boot_to_normal (P : TM0.Machine Γ Λ) (w : List Γ) (k : ℕ)
    (hk : k ≤ w.tail.length) :
    Turing.Reaches (modelTM0 P w).raw
      (cfg (boot w k hk) [] (w.tail.drop k))
      (cfg (.normal default w.headI) [] w.tail) := by
  induction k with
  | zero => simp only [boot,List.drop_zero]; exact .refl
  | succ k ih =>
    refine ReflTransGen.head ?_ (ih (Nat.le_of_succ_le hk))
    have step := go_left (M := modelTM0 P w) (q := boot w (k+1) hk)
      (q' := boot w k (Nat.le_of_succ_le hk)) (L := []) (R := w.tail.drop (k+1))
      (b := w.tail[k]) rfl
    rw [List.getElem_cons_drop hk] at step
    exact step

theorem loaded (P : TM0.Machine Γ Λ) (w : List Γ) :
    Turing.Reaches (modelTM0 P w).raw (modelTM0 P w).start
      (cfg (.normal default w.headI) [] w.tail) := by
  have h := boot_to_normal P w w.tail.length le_rfl
  rw [List.drop_length] at h
  have e : (modelTM0 P w).start =
      cfg (boot w w.tail.length le_rfl) [] [] := by
    simp only [Machine.start, modelTM0, cfg, Config.mk.injEq, true_and]
    funext i
    cases i <;> rfl
  rwa [e]

end Post

/-- The reduction accepts an ordinary TM0 program and an arbitrary finite input. -/
theorem modelTM0_stops (P : TM0.Machine Γ Λ) (w : List Γ) :
    (modelTM0 P w).Stops ↔ (TM0.eval P w).Dom := by
  rw [Machine.stops_dom, Turing.reaches_eval (Post.loaded P w)]
  have init : Post.represents w (TM0.init w : TM0.Cfg Γ Λ)
      (Post.cfg (.normal default w.headI) [] w.tail) :=
    ⟨default,w.headI,[],w.tail,rfl,rfl⟩
  exact Turing.tr_eval_dom (Post.respects P w) init

end Amplify

namespace Amplify.Post
open Turing Relation
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- Restrict a finitely supported TM0 program to its actual finite label set. -/
def shrink (P : TM0.Machine Γ Λ) (S : Finset Λ) [Inhabited S]
    (h : TM0.Supports P (↑S : Set Λ)) : TM0.Machine Γ S :=
  fun q x =>
    match hp : P q.val x with
    | none => none
    | some (q',a) => some (⟨q', h.2 hp q.property⟩,a)

def liftCfg {S : Finset Λ} (c : TM0.Cfg Γ S) : TM0.Cfg Γ Λ :=
  ⟨c.q.val,c.Tape⟩

theorem shrink_ok (P : TM0.Machine Γ Λ) (S : Finset Λ) [Inhabited S]
    (h : TM0.Supports P (↑S : Set Λ)) :
    Respects (TM0.step (shrink P S h)) (TM0.step P)
      (fun x y => liftCfg x = y) := by
  apply fun_respects.mpr
  rintro ⟨q,t⟩
  cases e : P q.val t.head with
  | none =>
    have ee : shrink P S h q t.head = none := by
      unfold shrink
      split <;> simp_all
    simp [TM0.step, liftCfg, ee, e, FRespects]
  | some pair =>
    obtain ⟨q',a⟩ := pair
    have ee : shrink P S h q t.head = some (⟨q',h.2 e q.property⟩,a) := by
      unfold shrink
      split
      · rename_i bad
        rw [e] at bad
        contradiction
      · rename_i p s hs
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans hs))
        rfl
    simp only [TM0.step, liftCfg, ee, Option.map_some, FRespects]
    apply TransGen.single
    simp [TM0.step, e]

end Amplify.Post

namespace Amplify
open Turing
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

def modelSupportedTM0 (P : TM0.Machine Γ Λ) (S : Finset Λ)
    (h : TM0.Supports P (↑S : Set Λ)) (w : List Γ) :
    Machine (Post.Control Γ S w) Γ :=
  letI : Inhabited S := ⟨⟨default, h.1⟩⟩
  modelTM0 (Post.shrink P S h) w

theorem modelSupportedTM0_stops (P : TM0.Machine Γ Λ) (S : Finset Λ)
    (h : TM0.Supports P (↑S : Set Λ)) (w : List Γ) :
    (modelSupportedTM0 P S h w).Stops ↔ (TM0.eval P w).Dom := by
  letI : Inhabited S := ⟨⟨default, h.1⟩⟩
  change (modelTM0 (Post.shrink P S h) w).Stops ↔ _
  rw [modelTM0_stops]
  exact (tr_eval_dom (Post.shrink_ok P S h) (a₁ := TM0.init w) (a₂ := TM0.init w) rfl).symm

end Amplify
