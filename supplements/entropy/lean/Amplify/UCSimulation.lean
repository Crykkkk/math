import Amplify.UCPackets

/-! Correctness of the bounded-block simulation, including empty-stack pops. -/
noncomputable section
namespace Amplify.U.Packet
open Turing Relation

variable {A Q : Type} {k : ℕ}

def logical (q : Q) (u : Buffer A k) (p : Bool → List (Block A k)) : Config Q A :=
  ⟨q,expand u p⟩

def physical (q : Q) (u : Buffer A k) (p : Bool → List (Block A k)) :
    Config (State Q A k) (Block A k) :=
  ⟨.live q u,p⟩

def view (p : Bool → List (Block A k)) (i : Bool) := (p i).head?

theorem raw_step (M : Machine Q A) (q : Q) (u : Buffer A k) (p : Bool → List (Block A k)) :
    (pack M k).raw (physical q u p) =
      (((M.action (logical q u p).guard).bind (advance u (view p))).map
        (physical q u p).move) := by
  have e : read u (physical q u p).top = (logical q u p).top := read_expanded u p
  simp only [Machine.raw, Machine.action, Config.guard]
  change Option.map _ ((M.step q (read u (physical q u p).top)).bind
    (advance u (physical q u p).top)) = _
  rw [e]
  rfl

theorem hard_step (q : Q) (u : Buffer A k) (p : Bool → List (Block A k)) (a : Act Q A)
    (h : u.stack a.s = []) :
    tr ((logical q u p).move a) ((physical q u p).move (hard u (view p) a)) := by
  refine ⟨a.q,receive a.s (view p a.s),_,?_,rfl,Or.inr ⟨!a.s,send u a,?_⟩⟩
  · simp only [logical, Config.move, Config.mk.injEq, true_and, physical, hard]
    funext i
    by_cases hi : i = a.s
    · subst i
      simp [expand, receive, view, h, tail_cells]
    · have e : i = !a.s := by cases i <;> cases e : a.s <;> simp_all
      simp [expand, receive, hi, send, ← e]
  · simp [physical, hard]

theorem internal_step (q : Q) (u : Buffer A k) (p : Bool → List (Block A k)) (a : Act Q A)
    (h : u.stack a.s ≠ []) (hp : ∃ i b, (p i).head? = some b) :
    tr ((logical q u p).move a) (physical a.q (adjust u a h) p) := by
  refine ⟨a.q,adjust u a h,p,?_,rfl,Or.inr hp⟩
  simp only [logical, Config.move, Config.mk.injEq, true_and]
  funext i
  by_cases hi : i = a.s
  · subst i
    simp only [expand, adjust, if_true]
    cases e : u.stack a.s with
    | nil => exact False.elim (h e)
    | cons x l => rfl
  · simp [expand, adjust, hi]

theorem bounce_back (M : Machine Q A) (q q' : Q) (u u' : Buffer A k)
    (p : Bool → List (Block A k)) (s : Bool) (b : Block A k) (h : (p s).head? = some b) :
    (pack M k).raw ((physical q u p).move (bounce q' u' (s,b))) =
      some (physical q' u' p) := by
  simp only [Machine.raw, Machine.action, Config.guard, Config.move, physical, bounce, pack,
    Option.map_some, Option.some.injEq, Config.mk.injEq, true_and]
  funext i
  by_cases hi : i = s
  · subst i
    simp
    cases e : p s with
    | nil => simp [e] at h
    | cons x l =>
      simp [e] at h
      simp [h]
  · have e : i = !s := by cases i <;> cases s <;> simp_all
    simp [e]

theorem respects (M : Machine Q A) (k : ℕ) :
    Turing.Respects M.raw (pack M k).raw tr := by
  rintro x y ⟨q,u,p,hx,hy,hok⟩
  change x = logical q u p at hx
  change y = physical q u p at hy
  rw [hx,hy,Machine.raw]
  cases e : M.action (logical q u p).guard with
  | none =>
    simp only [Option.map_none]
    rw [raw_step,e]
    rfl
  | some a =>
    simp only [Option.map_some]
    by_cases h : u.stack a.s = []
    · refine ⟨_, hard_step q u p a h, TransGen.single ?_⟩
      rw [raw_step,e]
      simp [advance,h]
    · have hp := hok.resolve_left (fun he => h (he _))
      obtain ⟨s,b,hs,hb⟩ := chooseBlock_spec (view p) hp
      let mid := (physical q u p).move (bounce a.q (adjust u a h) (s,b))
      refine ⟨_,internal_step q u p a h hp,TransGen.tail (b:=mid)
        (TransGen.single ?_) (bounce_back M q a.q u (adjust u a h) p s b hb)⟩
      rw [raw_step,e]
      simp [advance,h,hs,mid]

theorem packed_input (M : Machine Q A) (w : List (Block A k)) :
    (Turing.eval M.raw (Post.cfg M.init [] (w.flatMap Block.cells))).Dom ↔
    (Turing.eval (pack M k).raw (Post.cfg (pack M k).init [] w)).Dom := by
  symm
  apply Turing.tr_eval_dom (respects M k)
  refine ⟨M.init,empty,Post.stack [] w,?_,rfl,Or.inl (fun _ => rfl)⟩
  simp only [Post.cfg, Config.mk.injEq, true_and]
  funext i
  cases i <;> rfl

end Amplify.U.Packet
