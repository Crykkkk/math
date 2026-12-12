import Amplify.FixImplBack

/-! Cardinalities of the load, start and return root families. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}
namespace Roots

theorem canonical (fresh : Fresh M) (hn : 0 < n) (h : StopsOn M a n) :
    ∃ f : Flow M a, f.L 0 = 4^n ∧ f.R 0 = 1 ∧ f.L = loads n := by
  have h' := (stops_iff M a n).mp h
  let N := Nat.find h'
  have done : M.action (path M a n N).guard = none := Nat.find_spec h'
  have live : ∀ t < N, M.action (path M a n t).guard ≠ none := fun t ht => Nat.find_min h' ht
  have entry (t) : visits M a n N (input M a t) = if n = t then 16^n else 0 := by
    rw [visits_entry fresh live _ rfl]
    by_cases eq : n = t <;> simp [input_eq,eq]
  refine ⟨⟨loads n,returns n,visits M a n N,?_,?_,visits_finite,
    ∑ t ∈ range n, loads n t,?_,?_,?_,?_,?_,visits_next done⟩,
    by simp [loads,hn],by simp [returns,hn],rfl⟩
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


theorem finite_rows {w : ℕ → ℕ} (hw : {i | w i ≠ 0}.Finite) : Finite (Rows w) := by
  letI : Fintype {i : ℕ // w i ≠ 0} := hw.fintype
  let g : Rows w → (i : {i // w i ≠ 0}) × Fin (w i.val) :=
    fun y => ⟨⟨y.1,Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) y.2.isLt)⟩,y.2⟩
  let j : ((i : {i // w i ≠ 0}) × Fin (w i.val)) → Rows w :=
    fun y => ⟨y.1.val,y.2⟩
  exact Finite.of_injective g (Function.LeftInverse.injective (g:=j) (by intro x; rfl))

theorem finite (f : Flow M a) : Finite (V f) := by
  haveI := finite_rows f.finiteL
  haveI := finite_rows f.finiteR
  haveI := f.finite_roots
  unfold V
  infer_instance

theorem rows_count [Fintype (Rows (loads n))] :
    3 * Fintype.card (Rows (loads n)) + 4^n = 16^n := by
  let g : Frame.Loading n → Rows (loads n) :=
    fun x => ⟨x.1.val, Fin.cast (by simp [loads,x.1.isLt]) x.2⟩
  have h : Function.Bijective g := by
    constructor
    · rintro ⟨s,i⟩ ⟨t,j⟩ e
      have : s = t := Fin.ext (congrArg Sigma.fst e)
      subst t
      have e₂ := eq_of_heq (Sigma.mk.inj e).2
      have e₃ := congrArg Fin.val e₂
      have : i = j := Fin.ext e₃
      rw [this]
    · rintro ⟨t,i⟩
      have ht : t < n := by
        by_contra h
        have hi := i.isLt
        simp [loads,h] at hi
      refine ⟨⟨⟨t,ht⟩, Fin.cast (by simp [loads,ht]) i⟩,?_⟩
      simp [g]
  rw [← Fintype.card_congr (Equiv.ofBijective g h),Frame.loader_card]

variable (f : Flow M a) [Fintype (V f)]

theorem size_start : Fintype.card {v : V f // (loc f v).start} = f.L 0 := by
  let g : Fin (f.L 0) → {v : V f // (loc f v).start} :=
    fun i => ⟨.inl ⟨0,i⟩,rfl,rfl,rfl⟩
  have h : Function.Bijective g := by
    constructor
    · intro i j h
      exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).2
    · rintro ⟨(⟨t,i⟩|(_|_)),h⟩
      · cases t with
        | zero => exact ⟨i,rfl⟩
        | succ t => exact absurd h.2.2 (by simp [loc,input,Post.cfg,Post.stack,List.replicate_succ])
      · exact absurd h.1 (by simp [loc])
      · exact absurd h.1 (by simp [loc])
  rw [← Fintype.card_congr (Equiv.ofBijective g h),Fintype.card_fin]

theorem size_finish : Fintype.card {v : V f // (loc f v).finish} = f.R 0 := by
  let g : Fin (f.R 0) → {v : V f // (loc f v).finish} :=
    fun i => ⟨.inr (.inl ⟨0,i⟩),rfl,rfl⟩
  have h : Function.Bijective g := by
    constructor
    · intro i j h
      exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))).2
    · rintro ⟨(_|(⟨t,i⟩|_)),h⟩
      · exact absurd h.1 (by simp [loc])
      · cases t with
        | zero => exact ⟨i,rfl⟩
        | succ t => exact absurd h.2 (by simp [loc,input,Post.cfg,Post.stack,List.replicate_succ])
      · exact absurd h.1 (by simp [loc])
  rw [← Fintype.card_congr (Equiv.ofBijective g h),Fintype.card_fin]

theorem size_load (e : f.L = loads n) :
    3 * Fintype.card {v : V f // (loc f v).state = .load} + 4^n = 16^n := by
  let g : Rows f.L → {v : V f // (loc f v).state = .load} :=
    fun i => ⟨.inl i,rfl⟩
  have h : Function.Bijective g := by
    constructor
    · intro i j h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨(i|(_|_)),h⟩
      · exact ⟨i,rfl⟩
      · simp [loc] at h
      · simp [loc] at h
  letI : Fintype (Rows f.L) := Fintype.ofEquiv _ (Equiv.ofBijective g h).symm
  rw [← Fintype.card_congr (Equiv.ofBijective g h)]
  have aux (w : ℕ → ℕ) (e' : w = loads n) [Fintype (Rows w)] :
      3 * Fintype.card (Rows w) + 4^n = 16^n := by
    subst w
    exact rows_count
  exact aux f.L e

end Roots
open Roots

theorem has_routes (fresh : Fresh M) (hn : 0 < n) (done : StopsOn M a n) :
    Nonempty (Routes M a n) := by
  obtain ⟨f,s,t,u⟩ := canonical fresh hn done
  letI := Roots.finite f
  letI := Fintype.ofFinite (V f)
  have h := ok f
  unfold OK at h
  choose assign step using h
  exact ⟨{
    V := V f
    loc := loc f
    assign := assign
    step := step
    start := (size_start f).trans s
    finish := (size_finish f).trans t
    count := size_load f u }⟩
end Amplify.Fixed.Impl
