import Amplify.UMCube

/-! A negative description of a compact set by excluded prefixes. The
description can be an arbitrary list of exclusions. A surviving word need
not have infinite continuations. Positive mass will force such continuations. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Filter Topology
variable {J : Type} {D : List (J → Bool) → Prop} {w v : List (J → Bool)} {x : J → ℝ}

def Good (D : List (J → Bool) → Prop) (w : List (J → Bool)) : Prop :=
  ∀ u, u <+: w → ¬D u

def Body (D : List (J → Bool) → Prop) : Set (J → ℝ) :=
  {x | ∀ n, ∃ v, v.length = n ∧ Good D v ∧ x ∈ cube v}

theorem Good.prefix (h : Good D v) (p : w <+: v) : Good D w :=
  fun u t => h u (t.trans p)

theorem Good.self (h : Good D v) : ¬ D v := h v ⟨[],List.append_nil v⟩

theorem Body.unit (h : x ∈ Body D) (j : J) : 0 ≤ x j ∧ x j ≤ 1 := by
  obtain ⟨_,_,_,m⟩ := h 0
  exact cube_unit m j

theorem cube_closed (w : List (J → Bool)) : IsClosed (cube w) := by
  unfold cube
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro j
  rw [Set.setOf_and]
  exact (isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_apply j) continuous_const)

theorem cube_compact (w : List (J → Bool)) : IsCompact (cube w) := by
  refine (isCompact_Icc (a:=(0:J → ℝ)) (b:=fun _ => 1)).of_isClosed_subset (cube_closed w) ?_
  exact fun _ h => ⟨fun j => (cube_unit h j).1,fun j => (cube_unit h j).2⟩

theorem corner_mem (w : List (J → Bool)) : corner w ∈ cube w :=
  fun _ => ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

def layer (D : List (J → Bool) → Prop) (n : ℕ) : Set (J → ℝ) :=
  {x | ∃ v, v.length = n ∧ Good D v ∧ x ∈ cube v}

theorem layer_of_longer (h : Good D v) (hx : x ∈ cube v)
    {n : ℕ} (le : n ≤ v.length) : x ∈ layer D n :=
  ⟨v.take n,by rw [List.length_take,min_eq_left le],h.prefix (List.take_prefix _ _),
    cube_prefix hx (List.take_prefix _ _)⟩

theorem Body.of_longer (h : ∀ n : ℕ, ∃ v, n ≤ v.length ∧ Good D v ∧ x ∈ cube v) :
    x ∈ Body D := by
  intro n
  obtain ⟨v,l,g,m⟩ := h n
  exact layer_of_longer g m l

variable [Fintype J]

theorem layer_closed (D : List (J → Bool) → Prop) (n : ℕ) : IsClosed (layer D n) := by
  let V := {v : List (J → Bool) | v.length = n ∧ Good D v}
  have fin : V.Finite := by
    refine (Set.finite_range (fun f : Fin n → J → Bool => List.ofFn f)).subset ?_
    rintro v ⟨eq,_⟩
    subst n
    exact ⟨v.get,List.ofFn_get v⟩
  have eq : layer D n = ⋃ v ∈ V, cube v := by
    ext x
    simp only [layer,V,Set.mem_setOf_eq,Set.mem_iUnion,exists_prop,and_assoc]
  rw [eq]
  exact fin.isClosed_biUnion (fun _ _ => cube_closed _)

theorem Body.closed (D : List (J → Bool) → Prop) : IsClosed (Body D) := by
  unfold Body
  rw [Set.setOf_forall]
  exact isClosed_iInter (layer_closed D)

theorem Body.compact (D : List (J → Bool) → Prop) : IsCompact (Body D) := by
  refine (cube_compact ([] : List (J → Bool))).of_isClosed_subset (Body.closed D) ?_
  exact fun _ h => cube_nil.mpr (Body.unit h)

theorem live_meets (h : ∀ n : ℕ, ∃ v, w <+: v ∧ n ≤ v.length ∧ Good D v) :
    ¬Disjoint (cube w) (Body D) := by
  let P := fun n => cube w ∩ layer D n
  have desc : ∀ n, P (n+1) ⊆ P n := by
    rintro n x ⟨hw,v,len,g,hv⟩
    exact ⟨hw,layer_of_longer g hv (by omega)⟩
  have pos : ∀ n, (P n).Nonempty := by
    intro n
    obtain ⟨v,p,l,g⟩ := h n
    exact ⟨corner v,cube_prefix (corner_mem v) p,layer_of_longer g (corner_mem v) l⟩
  have closed : ∀ n, IsClosed (P n) :=
    fun n => (cube_closed w).inter (layer_closed D n)
  have cp : IsCompact (P 0) := (cube_compact w).of_isClosed_subset (closed 0) Set.inter_subset_left
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    P desc pos cp closed
  exact Set.not_disjoint_iff.mpr ⟨y,(Set.mem_iInter.mp hy 0).1,fun n => (Set.mem_iInter.mp hy n).2⟩

omit [Fintype J] in
theorem Body.eq_of_disjoint {P : Set (J → ℝ)} (closed : IsClosed P)
    (unit : ∀ x ∈ P, ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    Body (fun w => Disjoint (cube w) P) = P := by
  ext x
  constructor
  · intro h
    have close : ∀ n : ℕ, ∃ y ∈ P, ∀ j, |y j - x j| ≤ (1/2:ℝ)^n := by
      intro n
      obtain ⟨w,rfl,g,m⟩ := h n
      obtain ⟨y,hy,p⟩ := Set.not_disjoint_iff.mp g.self
      refine ⟨y,p,?_⟩
      intro j
      rw [abs_le]
      constructor <;> linarith only [hy j,m j]
    choose y good bound using close
    have lim : Tendsto y atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact bound n j)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact closed.mem_of_tendsto lim (Eventually.of_forall good)
  · intro hx n
    obtain ⟨w,l,m⟩ := exists_cube x (unit x hx) n
    exact ⟨w,l,fun u p => Set.not_disjoint_iff.mpr ⟨x,cube_prefix m p,hx⟩,m⟩

end Amplify.U.Stream
