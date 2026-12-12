import Amplify.UDevice

/-! The machine section of the table. Accept means existence of an actual
halting run from the given word in the right stack. These lemmas generalize
the fixed unary visit count to arbitrary input and initial weight. -/
noncomputable section
namespace Amplify.U.Device
open Classical Finset Turing
variable {Q A B J : Type} (d : Device Q A B J) (w : List B)

def path : ℕ → Config Q A
  | 0 => d.initial w
  | t+1 =>
    let x := path t
    match d.M.action x.guard with
    | none => x
    | some a => x.move a

def headAt : ℕ → ℤ
  | 0 => -(w.length:ℤ)
  | t+1 =>
    match d.M.action (d.path w t).guard with
    | none => headAt t
    | some a => headAt t + offset a.s

def accepts := (Turing.eval d.M.raw (d.initial w)).Dom

theorem path_step {t : ℕ} {a : Act Q A}
    (h : d.M.action (d.path w t).guard = some a) :
    d.path w (t+1) = (d.path w t).move a := by simp [path,h]

theorem head_step {t : ℕ} {a : Act Q A}
    (h : d.M.action (d.path w t).guard = some a) :
    d.headAt w (t+1) = d.headAt w t + offset a.s := by simp [headAt,h]

theorem accepts_iff :
    d.accepts w ↔ ∃ t, d.M.action (d.path w t).guard = none := by
  rw [accepts,Part.dom_iff_mem]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hr,hh⟩ := mem_eval.mp hc
    have e : ∃ t, d.path w t = c := by
      clear hh hc
      induction hr with
      | refl => exact ⟨0,rfl⟩
      | @tail b y _ hd ih =>
        obtain ⟨t,rfl⟩ := ih
        obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp hd
        exact ⟨t+1,d.path_step w e⟩
    obtain ⟨t,rfl⟩ := e
    exact ⟨t,Option.map_eq_none_iff.mp hh⟩
  · rintro ⟨t,e⟩
    refine ⟨_,mem_eval.mpr ⟨?_,show d.M.raw (d.path w t) = none by simp [Machine.raw,e]⟩⟩
    clear e
    induction t with
    | zero => exact .refl
    | succ t ih =>
      cases h : d.M.action (d.path w t).guard with
      | none => simpa [path,h] using ih
      | some b =>
        rw [d.path_step w h]
        exact ih.tail (show d.M.raw (d.path w t) =
          some ((d.path w t).move b) by simp [Machine.raw,h])

theorem length_bound (t : ℕ) : ((d.path w t).stack false).length +
    ((d.path w t).stack true).length ≤ w.length + t := by
  induction t with
  | zero => simp [path,initial]
  | succ t ih =>
    cases h : d.M.action (d.path w t).guard with
    | none => simp [path,h]; omega
    | some a =>
      rw [d.path_step w h]
      cases he : a.s <;> simp [Config.move,he] <;> omega

theorem head_bound (t : ℕ) : -(w.length:ℤ)-t ≤ d.headAt w t ∧
    d.headAt w t ≤ -(w.length:ℤ)+t := by
  induction t with
  | zero => simp [headAt]
  | succ t ih =>
    cases h : d.M.action (d.path w t).guard with
    | none => simp [headAt,h]; omega
    | some a =>
      rw [d.head_step w h]
      cases a.s <;> simp [offset] <;> omega

theorem exec_fits {t N : ℕ} (size : 2*(w.length+t) ≤ N) :
    Fits N true (d.headAt w t) (d.path w t).stack := by
  have a := d.length_bound w t
  have b := d.head_bound w t
  refine ⟨by omega,by omega,?_⟩
  intro s _
  cases s <;> simp [offset] <;> omega

def visits (n z : ℕ) (x : Config Q A) : ℕ :=
  ∑ t ∈ range (n+1), if d.path w t = x then z * 2^t else 0

theorem visits_finite (n z : ℕ) :
    {x | d.visits w n z x ≠ 0}.Finite := by
  apply ((finite_toSet (range (n+1))).image (d.path w)).subset
  intro x hx
  by_contra bad
  apply hx
  exact sum_eq_zero fun t ht => if_neg (fun e => bad ⟨t,ht,e⟩)

theorem visits_next {n : ℕ} (z : ℕ) (stop : d.M.action (d.path w n).guard = none)
    (x : Config Q A) (b : Act Q A) (act : d.M.action x.guard = some b) :
    2 * d.visits w n z x ≤ d.visits w n z (x.move b) := by
  have ne : d.path w n ≠ x := fun eq => by rw [eq,act] at stop; contradiction
  unfold visits
  rw [sum_range_succ,if_neg ne,add_zero,mul_sum, sum_range_succ']
  apply le_add_right
  apply sum_le_sum
  intro t _
  by_cases eq : d.path w t = x
  · have e : d.M.action (d.path w t).guard = some b := by rw [eq,act]
    rw [if_pos eq,d.path_step w e,eq,if_pos rfl,pow_succ]
    exact le_of_eq (by ring)
  · rw [if_neg eq,mul_zero]
    exact Nat.zero_le _

theorem visits_entry {n : ℕ} (z : ℕ) (fresh : Fixed.Fresh d.M)
    (live : ∀ t < n, d.M.action (d.path w t).guard ≠ none) (st : Stacks A) :
    d.visits w n z ⟨d.M.init,st⟩ = if d.pile w = st then z else 0 := by
  rw [visits,sum_range_succ']
  have h (t : ℕ) (ht : t ∈ range n) : d.path w (t+1) ≠ ⟨d.M.init,st⟩ := by
    intro eq
    cases e : d.M.action (d.path w t).guard with
    | none => exact live t (mem_range.mp ht) e
    | some b =>
      rw [d.path_step w e] at eq
      exact fresh _ _ e (congrArg Config.q eq)
  rw [sum_eq_zero (fun t ht => if_neg (h t ht))]
  simp [path,initial]

end Amplify.U.Device
