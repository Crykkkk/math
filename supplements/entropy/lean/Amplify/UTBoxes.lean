import Amplify.UTSection

/-! Exact overlap of dyadic cubes by natural-number comparisons. The
tests are non-strict because a point on a common boundary belongs to both. -/
noncomputable section
namespace Amplify.U.Stream.BoxTest
open Classical
variable {J : Type}

def num (w : List (J → Bool)) (j : J) : ℕ :=
  (w.foldr (fun b t => (t.1 * 2,t.2 + if b j then t.1 else 0)) ((1,0) : ℕ × ℕ)).2

private theorem num_aux (w : List (J → Bool)) (j : J) :
    (w.foldr (fun b t => (t.1 * 2,t.2 + if b j then t.1 else 0)) ((1,0) : ℕ × ℕ)).1 =
    2^w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons,List.length_cons,ih,pow_succ]

theorem num_cons (b : J → Bool) (w : List (J → Bool)) (j : J) :
    num (b::w) j = num w j + if b j then 2^w.length else 0 := by
  unfold num
  rw [List.foldr_cons]
  simp only [num_aux]

theorem num_eq (w : List (J → Bool)) (j : J) :
    (num w j:ℝ) = corner w j * (2:ℝ)^w.length := by
  induction w with
  | nil => simp [num]
  | cons b w ih =>
    rw [num_cons,corner_cons,List.length_cons,pow_succ]
    by_cases h : b j = true <;> simp [h,ih] <;> ring

theorem corner_div (w : List (J → Bool)) (j : J) :
    corner w j = (num w j:ℝ) / 2^w.length := by
  rw [num_eq,mul_div_cancel_right₀ _ (by positivity)]

theorem boundary (w v : List (J → Bool)) (j : J) :
    corner w j ≤ corner v j + (1/2:ℝ)^v.length ↔
      num w j * 2^v.length ≤ (num v j+1) * 2^w.length := by
  rw [corner_div w,corner_div v,div_pow,one_pow,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

def overlaps (w v : List (J → Bool)) : Prop :=
  ∀ j, num w j * 2^v.length ≤ (num v j+1) * 2^w.length ∧
    num v j * 2^w.length ≤ (num w j+1) * 2^v.length

theorem overlaps_iff (w v : List (J → Bool)) :
    overlaps w v ↔ ¬Disjoint (cube w) (cube v) := by
  simp only [overlaps,← boundary,Set.not_disjoint_iff]
  constructor
  · intro h
    refine ⟨fun j => max (corner w j) (corner v j),?_,?_⟩
    · exact fun j => ⟨le_max_left _ _,max_le (le_add_of_nonneg_right (by positivity)) (h j).2⟩
    · exact fun j => ⟨le_max_right _ _,max_le (h j).1 (le_add_of_nonneg_right (by positivity))⟩
  · rintro ⟨x,a,b⟩ j
    exact ⟨(a j).1.trans (b j).2,(b j).1.trans (a j).2⟩

variable [Fintype J] [Primcodable (J → Bool)]

theorem num_pr (j : J) : Primrec fun w => num w j := by
  let step := fun (_ : List (J → Bool)) (t : (J → Bool) × ℕ × ℕ) =>
    (t.2.1 * 2, t.2.2 + if t.1 j then t.2.1 else 0)
  have hb : Primrec (fun b : J → Bool => b j) := RecBridge.finite_primrec _
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    have hn : Primrec fun a : List (J → Bool) × (J → Bool) × ℕ × ℕ => a.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    exact (Primrec.nat_mul.comp hn (Primrec.const 2)).pair
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.ite
          (Primrec.eq.comp (hb.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
          hn (Primrec.const 0)))
  exact Primrec.snd.comp (Primrec.list_foldr Primrec.id (Primrec.const (1,0)) hs)

theorem overlaps_pr {A : Type} [Primcodable A] {w v : A → List (J → Bool)}
    (hw : Primrec w) (hv : Primrec v) : PrimrecPred (fun x => overlaps (w x) (v x)) := by
  have wp := Select.Cert.pow2_pr.comp (Primrec.list_length.comp hw)
  have vp := Select.Cert.pow2_pr.comp (Primrec.list_length.comp hv)
  apply Select.Cert.finite_all
  intro j
  have wn := (num_pr j).comp hw
  have vn := (num_pr j).comp hv
  exact (Primrec.nat_le.comp (Primrec.nat_mul.comp wn vp)
    (Primrec.nat_mul.comp (Primrec.succ.comp vn) wp)).and
    (Primrec.nat_le.comp (Primrec.nat_mul.comp vn wp)
      (Primrec.nat_mul.comp (Primrec.succ.comp wn) vp))

end Amplify.U.Stream.BoxTest
