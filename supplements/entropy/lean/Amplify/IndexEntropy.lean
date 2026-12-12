import Amplify.IndexPrune
import Amplify.Shannon

/-! A strict saving r in single-unicast index coding is equivalent to a
finite-alphabet strict violation of its entropy bound. -/
noncomputable section
namespace Amplify.Index
open Classical CQ
variable {X A Y V : Type} [Fintype X] [Fintype A]

theorem sum_divR (w : X → ℝ) (b : ℝ) :
    (∑ x, w x) / b = ∑ x, w x / b := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem gibbs (μ : Law X) (w : X → ℝ) (nn : ∀ x, 0 ≤ w x)
    (good : ∀ x, 0 < μ.w x → 0 < w x) (b : ℝ) (bp : 0 < b) (bd : ∑ x, w x ≤ b) :
    selfH μ + ∑ x, μ.w x * Real.log (w x) ≤ Real.log b := by
  have hs (x : X) : μ.w x * (-Real.log (μ.w x)) + μ.w x * Real.log (w x)
      ≤ w x / b - μ.w x + μ.w x * Real.log b := by
    rcases (μ.nonneg x).eq_or_lt with h | h
    · simpa [← h] using div_nonneg (nn x) bp.le
    have z := good x h
    have d := div_pos z bp
    have a := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos d h)) h.le
    rw [Real.log_div d.ne' h.ne', Real.log_div z.ne' bp.ne', mul_sub _ (_ / _) 1,
      mul_div_cancel₀ _ h.ne'] at a
    linarith
  rw [selfH, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => hs x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← sum_divR, ← Finset.sum_mul,
    μ.total]
  linarith [(div_le_one bp).mpr bd]

def kernel (μ : Law X) (u : X → Y) (v : X → A) (y : Y) (a : A) : ℝ :=
  classSum (Finset.univ.filter fun x => u x = y) v μ.w a /
    (∑ x : X with u x = y, μ.w x)

omit [Fintype A] in
theorem kernel_nonneg (μ : Law X) (u : X → Y) (v : X → A) (y : Y) (a : A) :
    0 ≤ kernel μ u v y a :=
  div_nonneg (Finset.sum_nonneg fun x _ => μ.nonneg x) (Finset.sum_nonneg fun x _ => μ.nonneg x)

theorem kernel_sum (μ : Law X) (u : X → Y) (v : X → A) (y : Y) :
    ∑ a, kernel μ u v y a ≤ 1 := by
  unfold kernel classSum
  rw [← sum_divR, Finset.sum_fiberwise (Finset.univ.filter fun x => u x = y) v μ.w]
  by_cases h : (∑ x : X with u x = y, μ.w x) = 0
  · simp [h]
  · exact (div_self h).le

omit [Fintype A] in
theorem kernel_at (μ : Law X) (u : X → Y) (v : X → A) (x : X) :
    kernel μ u v (u x) (v x) =
      μ.mass (Obs.read v ⊔ Obs.read u) x / μ.mass (Obs.read u) x := by
  unfold kernel classSum Law.mass
  rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [Obs.rel_sup, Obs.rel_read, and_comm, eq_comm]

variable [Fintype V] (G : Graph V)
def objective (μ : Law (V → A)) :=
  selfH μ - ∑ i, condH μ.H (coord A i) ((G i).sup (coord A))

theorem objective_bound [Nonempty A] (μ : Law (V → A)) (b : ℝ) (bp : 0 < b)
    (bd : ∀ S : Finset (V → A), Free G S → (S.card : ℝ) ≤ b) :
    objective G μ ≤ Real.log b := by
  let p := fun i => kernel μ (proj (G i)) (fun x => x i)
  let w := fun x => ∏ i : V, p i (proj (G i) x) (x i)
  obtain ⟨S,good,sz⟩ := free_prune G p
    (fun _ => kernel_nonneg _ _ _) (fun _ => kernel_sum _ _ _)
  have pn (x : V → A) (hx : 0 < μ.w x) (i : V) :
      0 < p i (proj (G i) x) (x i) := by
    unfold p
    rw [kernel_at]
    exact div_pos (μ.mass_pos_of_w_pos _ hx) (μ.mass_pos_of_w_pos _ hx)
  have h := gibbs μ w (fun _ => Finset.prod_nonneg fun _ _ => kernel_nonneg _ _ _ _ _)
    (fun x hx => Finset.prod_pos fun i _ => pn x hx i) b bp (sz.trans (bd S good))
  have eq : (∑ x, μ.w x * Real.log (w x)) =
      - ∑ i, condH μ.H (coord A i) ((G i).sup (coord A)) := by
    simp only [condH, Law.H, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    rw [show Real.log (w x) = ∑ i, Real.log (p i (proj (G i) x) (x i)) from
      Real.log_prod (fun i _ => (pn _ hx i).ne'), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold p
    rw [kernel_at, Real.log_div (μ.mass_pos_of_w_pos _ hx).ne' (μ.mass_pos_of_w_pos _ hx).ne',
      obs_proj]
    unfold coord
    ring
  rw [eq, ← sub_eq_add_neg] at h
  exact h


theorem cond_zero_support (μ : Law X) (a b : Obs X)
    (ok : ∀ x, 0 < μ.w x → ∀ y, 0 < μ.w y → Obs.rel b x y → Obs.rel a x y) :
    condH μ.H a b = 0 := by
  apply sub_eq_zero.mpr
  unfold Law.H
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  have eq : μ.mass (a ⊔ b) x = μ.mass b x := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases (μ.nonneg y).eq_or_lt with hy | hy
    · simp [← hy]
    exact if_congr (and_iff_right_of_imp (ok x hx y hy)) rfl rfl
  rw [eq]

theorem objective_of_free (S : Finset (V → A)) (fs : Free G S) (sn : 0 < S.card) :
    ∃ μ : Law (V → A), objective G μ = Real.log S.card := by
  let f : (V → A) → ℕ := fun x => if x ∈ S then 1 else 0
  have cf : count f = S.card := by simp [count,f]
  let μ := normal f (cf.symm ▸ sn)
  have support (x) (hx : 0 < μ.w x) : x ∈ S := by
    have h := hit_normal f (cf.symm ▸ sn) x hx
    by_contra no
    simp [f,no] at h
  have zero (i : V) : condH μ.H (coord A i) ((G i).sup (coord A)) = 0 :=
    cond_zero_support μ _ _ (fun x hx y hy e =>
      fs (support x hx) (support y hy) i ((rel_fin_sup _ _ _ _).mp e))
  have val : value μ f = Real.log S.card := (value_normal f _).trans (congrArg
    (fun n : ℕ => Real.log n) cf)
  have m0 : meanLog μ f = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    · simp [f,support x hx]
  rw [value,m0,add_zero] at val
  exact ⟨μ,by simp [objective,zero,val]⟩

def Beats (r : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : AddCommGroup A) (μ : Law (V → A)),
    (r:ℝ) * Real.log (Fintype.card A) < objective G μ

theorem saves_iff_entropy (r : ℕ) : Saves G r ↔ Beats G r := by
  rw [saves_iff]
  constructor
  · rintro ⟨A,fa,ga,S,e,h⟩
    have p : 0 < Fintype.card A ^ r := by positivity
    obtain ⟨μ,eq⟩ := objective_of_free G S e (p.trans h)
    refine ⟨A,fa,ga,μ,?_⟩
    rw [eq, ← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_lt_log (by positivity) (by exact_mod_cast h)
  · rintro ⟨A,fa,ga,μ,h⟩
    by_contra no
    have cap (S : Finset (V → A)) (fs : Free G S) :
        (S.card:ℝ) ≤ (Fintype.card A:ℝ)^r := by
      have z : S.card ≤ Fintype.card A ^ r := le_of_not_gt fun lt =>
        no ⟨A,fa,ga,S,fs,lt⟩
      exact_mod_cast z
    rw [← Real.log_pow] at h
    exact h.not_ge (objective_bound G μ _ (by positivity) cap)

end Amplify.Index
