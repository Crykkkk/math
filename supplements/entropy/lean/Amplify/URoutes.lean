import Amplify.USeed

/-! A whole finite set of labelled roots for each accepted word. -/
noncomputable section
namespace Amplify.U.Device
open Classical Finset Tree
variable {Q A B J : Type} [Fintype B] {d : Device Q A B J} {v : List B}
namespace Seed
variable (a : Seed d v)

theorem codeSupport (st : Stacks A) (j : Option J) (h : a.atWord st j ≠ 0) :
    st ∈ d.pile '' {w | ∃ i, a.int.W w i ≠ 0} := by
  by_cases k : ∃ w, d.pile w = st
  · obtain ⟨w,rfl⟩ := k
    rw [a.inside] at h
    exact ⟨w,⟨j,h⟩,rfl⟩
  exact absurd (a.outside st k j) h

theorem finiteBase : {st | ∃ b, a.base st b ≠ 0}.Finite := by
  have code := a.int.finite.image d.pile
  have run := (d.visits_finite v a.time (a.int.input v)).image Config.stack
  apply ((run.union code).union (code.image Gate.cut)).subset
  rintro st ⟨b,hb⟩
  cases b with
  | run q => exact Or.inl (Or.inl ⟨⟨q,st⟩,hb,rfl⟩)
  | value j => exact Or.inl (Or.inr (a.codeSupport st j hb))
  | child j b =>
    have hc : Gate.cut (Gate.cons (d.enc b) st) = st := by funext i; cases i <;> rfl
    exact Or.inr ⟨Gate.cons (d.enc b) st,a.codeSupport _ j hb,hc⟩

theorem finiteWeight : {st | ∃ q, a.weight q st ≠ 0}.Finite := by
  apply a.finiteBase.subset
  rintro st ⟨q,hq⟩
  cases q with
  | inl b => exact ⟨b,hq⟩
  | inr s =>
    by_contra nh
    apply hq
    rcases s with ⟨s,t⟩
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact by_contra fun hn => nh ⟨b,hn⟩

def flow : Flow d.table where
  weight := a.weight
  finite := a.finiteWeight
  fresh st h := by
    change a.base st (.run d.M.init) ≠ 0 at h
    rw [a.entry] at h
    have e : d.pile v = st := by_contra (fun hn => h (if_neg hn))
    rw [← e,d.pile_left]
  balance := a.balance

theorem left (j : Option J) (st : Stacks A) (h : a.flow.weight (d.value j) st ≠ 0) :
    st false = [] := by
  obtain ⟨w,_,rfl⟩ := a.codeSupport _ j h
  exact d.pile_left w

variable [Fintype Q] [Fintype J]
theorem counts (j : Option J) : a.flow.routes.count (d.value j) = a.int.W [] j := by
  rw [a.flow.count _ (a.left j)]
  change a.atWord (fun _ => []) j = _
  rw [← d.pile_nil,a.inside]

end Seed

theorem has_routes [Nonempty B] [Fintype Q] [Fintype J]
    (fresh : Fixed.Fresh d.M) (hv : d.accepts v) :
    ∃ R : Routes d.table, ∀ j, (R.count (d.value j):ℝ) = 2^v.length * ray d.bit v j := by
  obtain ⟨a⟩ := seed_exists fresh hv
  refine ⟨a.flow.routes, fun j => ?_⟩
  rw [a.counts,a.int.root]

end Amplify.U.Device
