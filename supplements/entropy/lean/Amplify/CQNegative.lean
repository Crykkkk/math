import Amplify.CQUniform

/-!
A strict violation by a translation-invariant observation on a finite additive
group gives a set database with exactly the same logarithmic gap.
-/
noncomputable section
namespace Amplify.CQ
open Classical

variable {ι Ω : Type} (v : ι → Obs Ω)

/-- The label of a coordinate is its entire equivalence class.
All coordinates use one finite domain. -/
def encode (x : Ω) (i : ι) (z : Ω) : Prop := Obs.rel (v i) x z

theorem encode_eq (x y : Ω) :
    encode v x = encode v y ↔ ∀ i, Obs.rel (v i) x y := by
  constructor
  · intro h i
    change encode v x i y
    rw [h]
    exact Obs.rfl_rel _ _
  · intro h
    exact funext fun i => funext fun z => propext (Obs.rel_left_iff (h i) z)

theorem read_encode (S : Finset ι) :
    Obs.read (proj S ∘ encode v) = S.sup v := by
  apply Obs.ext
  intro x y
  rw [Obs.rel_read, rel_fin_sup]
  constructor
  · intro h i hi
    change (proj S ∘ encode v) x ⟨i,hi⟩ y
    rw [h]
    exact Obs.rfl_rel _ _
  · intro h
    exact funext fun i => funext fun z => propext (Obs.rel_left_iff (h i i.property) z)

def imageDB : DB ι (Ω → Prop) where
  R := imageWeight (encode v)
  U S := imageWeight (proj S ∘ encode v)

theorem isSet_image : IsSet (imageDB v) :=
  ⟨image_set _, fun _ => image_set _⟩

theorem block_image (P : List (Finset ι)) :
    block (imageDB v) P = (imageDB v).R := by
  induction P with
  | nil => exact block_nil _
  | cons S P ih =>
    funext x
    rw [block_cons, ih]
    by_cases hx : ∃ u, encode v u = x
    · obtain ⟨u,rfl⟩ := hx
      have he : (imageDB v).U S (proj S (encode v u)) = 1 :=
        image_at (proj S ∘ encode v) u
      rw [he, one_mul]
    · have hz : (imageDB v).R x = 0 := if_neg hx
      rw [hz, mul_zero]

variable [Fintype ι] [Fintype Ω] [AddCommGroup Ω]
variable (hr : ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y)

include hr

omit [Fintype ι] [Fintype Ω] in
theorem stable_encode : Stable (encode v) := by
  intro x y d
  simp only [encode_eq, hr]

omit [Fintype ι] [Fintype Ω] in
theorem stable_proj (S : Finset ι) : Stable (proj S ∘ encode v) := by
  intro x y d
  rw [← Obs.rel_read, ← Obs.rel_read (proj S ∘ encode v) x y, read_encode]
  simp only [rel_fin_sup, hr]

omit [Fintype ι] in
theorem H_proj (S : Finset ι) :
    (Law.uniform Ω).H (S.sup v) = Real.log (count ((imageDB v).U S)) := by
  rw [← read_encode]
  exact stable_entropy (stable_proj v hr S)

omit [Fintype ι] in
theorem leaves_image (k : ℕ) (P : List (Finset ι)) :
    0 < leaves (imageDB v) (k+1) P ∧
      Real.log (leaves (imageDB v) (k+1) P) = part (Law.uniform Ω).H v P := by
  induction P with
  | nil => simp [part]
  | cons S P ih =>
    obtain ⟨hp,he⟩ := ih
    have hu : 0 < count ((imageDB v).U S) := image_count_pos _
    have hw : (fun u => (imageDB v).U S u ^ (k+1)) = (imageDB v).U S :=
      funext (image_power _ _)
    rw [leaves_cons, hw]
    refine ⟨Nat.mul_pos hu hp, ?_⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hp).ne',
        he, ← H_proj v hr S]
    simp [part]

/-- Number of completions of one negative leaf over a fixed root tuple. -/
def completions (S : Finset ι) :=
  margin (proj S) (imageDB v).R (proj S (encode v 0))

theorem image_margin (S : Finset ι) (x : Ω) :
    (margin (proj S) (imageDB v).R (proj S (encode v x)) : ℝ) =
      (count (imageDB v).R : ℝ) * (count ((imageDB v).U S) : ℝ)⁻¹ :=
  stable_margin (stable_encode v hr) (stable_proj v hr S) x

theorem star_image_step (S : Finset ι) (N : List (Finset ι)) :
    count (star (imageDB v) (S::N)) =
      completions v S * count (star (imageDB v) N) := by
  unfold count
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_cons]
  by_cases hx : ∃ u, encode v u = x
  · obtain ⟨u,rfl⟩ := hx
    have he := (image_margin v hr S u).trans (image_margin v hr S 0).symm
    rw [show margin (proj S) (imageDB v).R (proj S (encode v u)) =
      completions v S from Nat.cast_injective (R := ℝ) he]
  · have hz : (imageDB v).R x = 0 := if_neg hx
    simp [star,hz]

theorem star_image (N : List (Finset ι)) :
    0 < count (star (imageDB v) N) ∧
    Real.log (count (star (imageDB v) N)) =
      ((N.length+1 : ℕ) : ℝ) * Real.log (count (imageDB v).R) -
        part (Law.uniform Ω).H v N := by
  have hR : 0 < count (imageDB v).R := image_count_pos _
  induction N with
  | nil => simp [part,hR]
  | cons S N ih =>
    obtain ⟨hp,he⟩ := ih
    have hu : 0 < count ((imageDB v).U S) := image_count_pos _
    have hc : 0 < completions v S :=
      margin_pos (proj S) (imageDB v).R (x := encode v 0) (by simp [imageDB])
    have hm : (completions v S : ℝ) =
        (count (imageDB v).R : ℝ) * (count ((imageDB v).U S) : ℝ)⁻¹ :=
      image_margin v hr S 0
    rw [star_image_step v hr S N]
    refine ⟨Nat.mul_pos hc hp, ?_⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hc).ne' (Nat.cast_pos.mpr hp).ne',
        he, hm, ← div_eq_mul_inv, Real.log_div (Nat.cast_pos.mpr hR).ne'
        (Nat.cast_pos.mpr hu).ne', ← H_proj v hr S, List.length_cons,
        Nat.cast_add, Nat.cast_one]
    simp only [part,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem image_gap (P N : List (Finset ι)) :
    0 < valA (imageDB v) P N ∧ 0 < valB (imageDB v) P N ∧
    Real.log (valB (imageDB v) P N) =
      Real.log (valA (imageDB v) P N) + score (Law.uniform Ω) v P N := by
  have hR : 0 < count (imageDB v).R := image_count_pos _
  obtain ⟨hs,he⟩ := star_image v hr N
  obtain ⟨hl,hp⟩ := leaves_image v hr N.length P
  unfold valA valB
  rw [block_image]
  refine ⟨Nat.pow_pos hR, Nat.mul_pos hs hl, ?_⟩
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hs).ne' (Nat.cast_pos.mpr hl).ne',
    he, hp, Nat.cast_pow, Real.log_pow]
  unfold score linval
  ring

omit hr in
theorem not_set_of_bad (P N : List (Finset ι)) {X : Type} [Fintype X] [AddCommGroup X]
    (u : ι → Obs X) (h : score (Law.uniform X) u P N < 0)
    (hst : ∀ i x y d, Obs.rel (u i) (x+d) (y+d) ↔ Obs.rel (u i) x y) :
    ¬ SetHolds P N := by
  intro hc
  have hv := hc (imageDB u) (isSet_image u)
  obtain ⟨ha, _, he⟩ := image_gap u hst P N
  have ht := Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hv)
  linarith only [ht,he,h]

end Amplify.CQ
