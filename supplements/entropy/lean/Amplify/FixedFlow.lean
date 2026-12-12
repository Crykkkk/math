import Amplify.FixedScale

/-! Finite multiplicities for the fixed-template construction.
Equal execution configurations are aggregated. No acyclicity or
injectivity of the entire transition table is assumed. -/
noncomputable section
namespace Amplify.Fixed
open Classical Finset Turing
variable {Q A : Type} (M : Machine Q A) (a : A)

def nextCfg (x : Config Q A) :=
  match M.action x.guard with
  | none => x
  | some b => x.move b

def path (n : ℕ) : ℕ → Config Q A
  | 0 => input M a n
  | t+1 => nextCfg M (path n t)

theorem path_step {n t : ℕ} {b : Act Q A}
    (h : M.action (path M a n t).guard = some b) :
    path M a n (t+1) = (path M a n t).move b := by
  simp [path,nextCfg,h]

theorem stops_iff (n : ℕ) :
    StopsOn M a n ↔ ∃ t, M.action (path M a n t).guard = none := by
  rw [StopsOn,Part.dom_iff_mem]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hr,hh⟩ := mem_eval.mp hc
    have e : ∃ t, path M a n t = c := by
      clear hh hc
      induction hr with
      | refl => exact ⟨0,rfl⟩
      | @tail b d _ hd ih =>
        obtain ⟨t,rfl⟩ := ih
        obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp hd
        exact ⟨t+1,path_step M a e⟩
    obtain ⟨t,rfl⟩ := e
    exact ⟨t,Option.map_eq_none_iff.mp hh⟩
  · rintro ⟨t,e⟩
    refine ⟨_,mem_eval.mpr ⟨?_,show M.raw (path M a n t) = none by simp [Machine.raw,e]⟩⟩
    clear e
    induction t with
    | zero => exact .refl
    | succ t ih =>
      cases h : M.action (path M a n t).guard with
      | none => simpa [path,nextCfg,h] using ih
      | some b =>
        rw [path_step M a h]
        exact ih.tail (show M.raw (path M a n t) =
          some ((path M a n t).move b) by simp [Machine.raw,h])

structure Flow where
  L : ℕ → ℕ
  R : ℕ → ℕ
  W : Config Q A → ℕ
  finiteL : {t | L t ≠ 0}.Finite
  finiteR : {t | R t ≠ 0}.Finite
  finiteW : {x | W x ≠ 0}.Finite
  D : ℕ
  cost : ∀ n, ∑ t ∈ range n, L t ≤ D
  load : ∀ t, 4*L t ≤ L (t+1) + W (input M a (t+1))
  entry : ∀ t, W (input M a (t+1)) ≤ 16*R t
  pop : ∀ t, R (t+1) ≤ 16*R t
  fresh : ∀ x, x.q = M.init → W x ≠ 0 → ∃ t, x = input M a t
  exec : ∀ x b, M.action x.guard = some b → 2*W x ≤ W (x.move b)

def visits (n N : ℕ) (x : Config Q A) : ℕ :=
  ∑ t ∈ range (N+1), if path M a n t = x then 16^n * 2^t else 0

variable {M a} {n N : ℕ}

theorem visits_finite : {x | visits M a n N x ≠ 0}.Finite := by
  apply ((finite_toSet (range (N+1))).image (path M a n)).subset
  intro x hx
  by_contra bad
  apply hx
  apply sum_eq_zero
  intro t ht
  exact if_neg (fun e => bad ⟨t,ht,e⟩)

theorem visits_next (stop : M.action (path M a n N).guard = none)
    (x : Config Q A) (b : Act Q A) (act : M.action x.guard = some b) :
    2 * visits M a n N x ≤ visits M a n N (x.move b) := by
  have ne : path M a n N ≠ x := fun eq => by rw [eq,act] at stop; contradiction
  unfold visits
  rw [sum_range_succ,if_neg ne,add_zero,mul_sum, sum_range_succ']
  apply le_add_right
  apply sum_le_sum
  intro t _
  by_cases eq : path M a n t = x
  · have e : M.action (path M a n t).guard = some b := by rw [eq,act]
    rw [if_pos eq,path_step M a e,eq,if_pos rfl,pow_succ]
    exact le_of_eq (by ring)
  · rw [if_neg eq,mul_zero]
    exact Nat.zero_le _

theorem visits_entry (fresh : Fresh M)
    (live : ∀ t < N, M.action (path M a n t).guard ≠ none)
    (x : Config Q A) (hx : x.q = M.init) :
    visits M a n N x = if input M a n = x then 16^n else 0 := by
  rw [visits,sum_range_succ']
  have h (t : ℕ) (ht : t ∈ range N) : path M a n (t+1) ≠ x := by
    intro eq
    cases e : M.action (path M a n t).guard with
    | none => exact live t (mem_range.mp ht) e
    | some b =>
      rw [path_step M a e] at eq
      exact fresh _ _ e ((congrArg Config.q eq).trans hx)
  rw [sum_eq_zero (fun t ht => if_neg (h t ht))]
  simp [path]

theorem input_eq (i j : ℕ) : input M a i = input M a j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  simpa [input,Post.cfg,Post.stack] using
    congrArg (fun x : Config Q A => (x.stack true).length) h

def loads (n t : ℕ) : ℕ := if t < n then 4^n * 4^t else 0
def returns (n t : ℕ) : ℕ := if t < n then 16^t else 0

theorem load_total (n : ℕ) :
    3 * (∑ t ∈ range n, loads n t) + 4^n = 16^n := by
  have h : (∑ t ∈ range n, loads n t) = 4^n * ∑ t ∈ range n, 4^t := by
    rw [mul_sum]
    exact sum_congr rfl (fun t ht => if_pos (mem_range.mp ht))
  rw [h, show (16:ℕ)^n = 4^n * 4^n by rw [← mul_pow]; norm_num]
  have g : 3 * (∑ t ∈ range n, 4^t : ℕ) + 1 = 4^n := by
    clear h
    induction n with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; omega
  calc
    _ = 4^n * (3 * (∑ t ∈ range n, 4^t) + 1) := by ring
    _ = _ := by rw [g]

theorem make_flow (fresh : Fresh M) (hn : 0 < n) (h : StopsOn M a n) :
    ∃ f : Flow M a, f.L 0 = 4^n ∧ f.R 0 = 1 ∧ 3*f.D + 4^n = 16^n := by
  have h' := (stops_iff M a n).mp h
  let N := Nat.find h'
  have done : M.action (path M a n N).guard = none := Nat.find_spec h'
  have live : ∀ t < N, M.action (path M a n t).guard ≠ none := fun t ht => Nat.find_min h' ht
  have entry (t) : visits M a n N (input M a t) = if n = t then 16^n else 0 := by
    rw [visits_entry fresh live _ rfl]
    by_cases eq : n = t <;> simp [input_eq,eq]
  refine ⟨⟨loads n,returns n,visits M a n N,?_,?_,visits_finite,
    ∑ t ∈ range n, loads n t,?_,?_,?_,?_,?_,visits_next done⟩,
    by simp [loads,hn],by simp [returns,hn],load_total n⟩
  · exact (finite_toSet (range n)).subset (fun t ht =>
      mem_range.mpr (by_contra fun hn' => ht (if_neg hn')))
  · exact (finite_toSet (range n)).subset (fun t ht =>
      mem_range.mpr (by_contra fun hn' => ht (if_neg hn')))
  · intro m
    by_cases b : m ≤ n
    · exact sum_le_sum_of_subset (range_mono b)
    · exact le_of_eq (sum_subset (range_mono (le_of_not_ge b)) (fun t _ ht =>
        if_neg (fun h => ht (mem_range.mpr h)))).symm
  · intro t
    rw [entry]
    by_cases ht : t < n
    · rw [loads,if_pos ht]
      rcases (Nat.succ_le_of_lt ht).eq_or_lt with eq|lt
      · rw [if_pos eq.symm,← eq,show (16:ℕ)^(t+1) = 4^(t+1) * 4^(t+1) by rw [← mul_pow]; norm_num]
        refine le_trans ?_ (Nat.le_add_left _ _)
        rw [pow_succ]; exact le_of_eq (by ring)
      · rw [loads,if_pos lt,pow_succ]
        exact le_trans (le_of_eq (by ring)) (Nat.le_add_right _ _)
    · simp [loads,ht]
  · intro t
    rw [entry]
    split
    · rename_i eq
      rw [eq,returns,if_pos (Nat.lt_succ_self _),pow_succ,mul_comm]
    · exact Nat.zero_le _
  · intro t
    by_cases ht : t+1 < n
    · rw [returns,if_pos ht,returns,if_pos (by omega),pow_succ,mul_comm]
    · simp [returns,ht]
  · intro x q pos
    rw [visits_entry fresh live _ q] at pos
    by_cases e : input M a n = x
    · exact ⟨n,e.symm⟩
    · simp [e] at pos

end Amplify.Fixed
