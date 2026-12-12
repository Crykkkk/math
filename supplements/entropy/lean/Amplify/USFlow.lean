import Amplify.USWeights

/-! Exact support and error terms for the truncated stream. -/
noncomputable section
namespace Amplify.U.Stream.Runs
open Classical Finset
variable {Q A J : Type} {d : Dev Q A J} {v : Word J} [Fintype J] (r : Runs d v)

theorem active_left (i : Option J) (st : Stacks A) (m : r.weight (read d i) st ≠ 0) :
    st false = [] := by
  rw [r.read_weight] at m
  have p := occupied (Nat.ne_of_gt ((Nat.pos_of_ne_zero m).trans_le (pile_le st i)))
  obtain ⟨w,_,rfl⟩ := mem_image.mp p
  rfl

theorem partial_le (i : Option J) (n : Fin ((terms Q i).length + 1)) (st : Stacks A) :
    r.weight (.inr ⟨i,n⟩) st ≤ resource d v st := by
  have p : r.weight (.inr ⟨i,n⟩) st ≤ r.weight (Stream.total i) st := by
    rw [r.total_weight,weight,sum]
    have a := congrArg (fun l => (l.map (r.base st)).sum)
      (List.take_append_drop n.val (terms Q i))
    simp only [List.map_append,List.sum_append] at a
    exact le_of_le_of_eq (Nat.le_add_right _ _) a
  refine p.trans (le_trans ?_ (pile_le _ i))
  rw [← r.read_weight,r.discrepancy]
  exact Nat.le_add_right _ _

theorem small_base (st : Stacks A) (b : Base Q J) :
    r.base st b ≤ resource d v st ∨ ∃ q, r.base st b = r.work ⟨q,st⟩ := by
  cases b with
  | run q => exact .inr ⟨q,rfl⟩
  | digit j => exact .inl (pile_le st (some j))
  | slack j => exact .inl (Nat.sub_le _ _)
  | shift i b => exact .inl (child_le st i b)

theorem finite_support : {st | ∃ q, r.weight q st ≠ 0}.Finite := by
  refine (((prefixes v).image d.pile).finite_toSet.union (r.finite.image Config.stack)).subset ?_
  rintro st ⟨b,h⟩
  cases b with
  | inl b =>
    change r.base st b ≠ 0 at h
    rcases r.small_base st b with he | ⟨q,he⟩
    · exact Or.inl (occupied ((Nat.pos_of_ne_zero h).trans_le he).ne')
    · rw [he] at h
      exact Or.inr ⟨⟨q,st⟩,h,rfl⟩
  | inr p =>
    exact Or.inl (occupied ((Nat.pos_of_ne_zero h).trans_le (r.partial_le p.1 p.2 st)).ne')

def error (st : Stacks A) := last d v st + r.loss st

theorem execution (g : Guard Q A) (st : Stacks A) :
    let f := line d (.execute g)
    f.Matches st → (∑ i, r.weight (f.old i) st) ≤
      (∑ j, r.weight (f.new j) (f.shift st)) + r.error st := by
  dsimp only [line]
  cases h : d.M.action g with
  | none =>
    intro hm
    have he : (Config.mk g.1 st).guard = g :=
      Prod.ext rfl (funext fun i => hm i (Or.inl rfl))
    have hz := r.halt ⟨g.1,st⟩ (he.symm ▸ h)
    simp [reject,Gate.one,weight,run,base,hz]
  | some a =>
    intro hm
    have he : (Config.mk g.1 st).guard = g :=
      Prod.ext rfl (funext fun i => hm i (Or.inl rfl))
    have p := r.step ⟨g.1,st⟩ a (by rw [he,h])
    simp only [Option.elim_some,advance_shift]
    simpa [advance,Gate.one,Gate.two,Fin.sum_univ_two,weight,run,base,two_mul,Config.move] using
      p.trans (Nat.add_le_add_left (Nat.le_add_left _ (last d v st)) _)

theorem balance (i : Instr Q A J) (st : Stacks A) :
    let f := line d i
    f.Matches st → (∑ a, r.weight (f.old a) st) ≤
      (∑ j, r.weight (f.new j) (f.shift st)) + r.error st := by
  have free {q : Rule (State Q J) A} (p : Gate.Paid r.weight q) (h : q.Matches st) :
      (∑ a, r.weight (q.old a) st) ≤
        (∑ j, r.weight (q.new j) (q.shift st)) + r.error st :=
    (p st h).trans (Nat.le_add_right _ _)
  cases i with
  | start i t rev =>
    apply free
    apply Gate.pay_plus
    intro u
    simp [zero,acc,weight]
  | add i n t rev =>
    apply free
    apply Gate.pay_plus
    intro u
    simp only [weight,acc,List.take_succ_eq_append_getElem n.isLt,List.map_append,
      List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  | cap j t rev =>
    apply free
    apply Gate.pay_plus
    intro u
    rw [r.read_weight,r.read_weight]
    exact Nat.add_sub_of_le (pile_le u (some j))
  | same i t rev =>
    dsimp only [line]
    intro _
    have h := r.discrepancy i st
    have E : (Gate.same d.pad t (read d i) (Stream.total i) rev).shift st = st := by
      cases rev <;> rfl
    rw [E]
    cases rev <;> simp [Gate.same,Gate.stationary,Gate.one,error] <;> split at h <;> omega
  | down i b t =>
    apply free
    apply Gate.pay_push
    intro u
    rw [r.read_weight]; rfl
  | up i b =>
    apply free
    apply Gate.pay_pop
    intro u
    rw [r.read_weight]; rfl
  | execute g => exact r.execution g st

def flow : PartialFlow (table d) where
  weight := r.weight
  finite := r.finite_support
  fresh := r.active_left none
  error _ := r.error
  balance := r.balance

variable [Fintype Q]
theorem counts (i : Option J) : r.flow.routes.count (read d i) = amount v [] i := by
  rw [r.flow.count _ (r.active_left i)]
  change r.weight _ (fun _ => []) = _
  rw [r.read_weight,← d.pile_nil,pile_in]
end Amplify.U.Stream.Runs
