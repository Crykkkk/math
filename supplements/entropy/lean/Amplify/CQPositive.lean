import Amplify.CQKL

/-! A valid linear information inequality gives containment for all finite bag inputs. -/
noncomputable section
namespace Amplify.CQ
open Classical
variable {ι D : Type} [Fintype ι] [Fintype D]
variable (db : DB ι D) (μ : Law (ι → D))

private theorem positive_terms (k : ℕ) (P : List (Finset ι)) (h : hit μ (block db P)) :
    hit μ db.R ∧ 0 < leaves db k P ∧
    (k : ℝ) * value μ (block db P) + part μ.H (coord D) P ≤
      (k : ℝ) * value μ db.R + Real.log (leaves db k P) := by
  induction P with
  | nil => simp_all [part]
  | cons S P ih =>
    have hb := funext (block_cons db S P)
    rw [hb] at h ⊢
    have hu : hit μ (fun x => db.U S (proj S x)) :=
      fun x hx => Nat.pos_of_mul_pos_right (h x hx)
    have ht : hit μ (block db P) := fun x hx => Nat.pos_of_mul_pos_left (h x hx)
    obtain ⟨hr,hl,hi⟩ := ih ht
    have hsum : 0 < count (fun u => db.U S u ^ k) := by
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ x, μ.w x ≠ 0 by rw [μ.total]; exact one_ne_zero)
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨proj S x, Finset.mem_univ _, pow_pos (hu x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))) k⟩
    have he := projected_bound (μ := μ) (u := db.U S) (proj S) k hu
    rw [obs_proj] at he
    rw [leaves_cons]
    refine ⟨hr, Nat.mul_pos hsum hl, ?_⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hsum).ne'
      (Nat.cast_pos.mpr hl).ne']
    unfold value at hi ⊢
    rw [meanLog_mul hu ht, show part μ.H (coord D) (S::P) =
      μ.H (S.sup (coord D)) + part μ.H (coord D) P by simp [part]]
    linarith only [hi, he]

private theorem negative_terms (N : List (Finset ι)) (h : hit μ db.R) :
    hit μ (star db N) ∧
    (((N.length+1 : ℕ) : ℝ) * value μ db.R) ≤
      part μ.H (coord D) N + value μ (star db N) := by
  induction N with
  | nil => simp [h, part]
  | cons S N ih =>
    obtain ⟨ht,hi⟩ := ih
    have hm : hit μ (fun x => margin (proj S) db.R (proj S x)) :=
      fun x hx => margin_pos (proj S) db.R (h x hx)
    have he := value_push h (proj S)
    unfold value at he
    rw [selfH_push, obs_proj, meanLog_push] at he
    rw [funext (star_cons db S N)]
    refine ⟨fun x hx => Nat.mul_pos (hm x hx) (ht x hx), ?_⟩
    unfold value at hi ⊢
    rw [meanLog_mul hm ht, show part μ.H (coord D) (S::N) =
      μ.H (S.sup (coord D)) + part μ.H (coord D) N by simp [part],
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [hi,he]

theorem query_bound (P N : List (Finset ι)) (h : 0 < count (block db P)) :
    0 < valB db P N ∧
    Real.log (valA db P N) + score (normal (block db P) h) (coord D) P N ≤
      Real.log (valB db P N) := by
  let ν := normal (block db P) h
  obtain ⟨hr,hl,hp⟩ := positive_terms db ν (N.length + 1) P (hit_normal _ h)
  obtain ⟨ht,hn⟩ := negative_terms db ν N hr
  have hc := hit_count ht
  have hu := value_bound ht
  have hv : value ν (block db P) = Real.log (count (block db P)) := value_normal _ h
  refine ⟨Nat.mul_pos hc hl, ?_⟩
  rw [hv] at hp
  change Real.log (valA db P N) + score ν (coord D) P N ≤ Real.log (valB db P N)
  unfold valA valB score linval
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr hc).ne' (Nat.cast_pos.mpr hl).ne']
  linarith only [hp,hn,hu]

omit [Fintype D] in
theorem bag_of_valid (P N : List (Finset ι))
    (h : ∀ {X : Type} [Fintype X] (ν : Law X) (v : ι → Obs X), 0 ≤ score ν v P N) :
    BagHolds P N := by
  intro D _ d
  by_cases hz : count (block d P) = 0
  · simp [valA, hz]
  have ha : 0 < count (block d P) := Nat.pos_of_ne_zero hz
  have hp : 0 < valA d P N := Nat.pow_pos ha
  obtain ⟨hb,he⟩ := query_bound d P N ha
  have hv := h (normal (block d P) ha) (coord D)
  have hl : Real.log (valA d P N) ≤ Real.log (valB d P N) :=
    (le_add_of_nonneg_right hv).trans he
  exact Nat.cast_le.mp ((Real.log_le_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hb)).mp hl)

end Amplify.CQ
