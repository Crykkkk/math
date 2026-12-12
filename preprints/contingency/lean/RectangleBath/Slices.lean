import RectangleBath.Boundary

/-! Transfer from conditioned row blocks to the actual rectangle losses.
A Slice is the identification of a row block with a two-row table and
of its refinements with two-column updates. All sums are finite. -/
noncomputable section
open Real Finset
namespace RectangleBath
variable {Ω I J : Type} [Fintype Ω] [DecidableEq I] [DecidableEq J] {n : ℕ}

structure Slice (o : Ω → I) (fine : Two.Pair n → Ω → J) (x : Ω) where
  c : Fin n → ℕ
  r : ℕ
  embed : Two.Table c r → Ω
  inj : Function.Injective embed
  image : ∀ y, o y = o x ↔ ∃ z, embed z = y
  sub : ∀ p y z, fine p y = fine p z → o y = o z
  fibers : ∀ p u v, fine p (embed u) = fine p (embed v) ↔ Two.seen p u = Two.seen p v

omit [Fintype Ω] in
lemma avg_bij {A : Type} (s : Finset A) (t : Finset Ω) (e : A → Ω)
    (inj : Function.Injective e) (mem : ∀ z, z ∈ s ↔ e z ∈ t)
    (onto : ∀ y ∈ t, ∃ z, e z = y) (f : Ω → ℝ) :
    (∑ y ∈ t, f y) / (t.card : ℝ) = (∑ z ∈ s, f (e z)) / (s.card : ℝ) := by
  have m (z) (hz : z ∈ s) := (mem z).mp hz
  have i (z) (_ : z ∈ s) (w) (_ : w ∈ s) (h : e z = e w) := inj h
  have b (y) (hy : y ∈ t) : ∃ z, ∃ _ : z ∈ s, e z = y := by
    obtain ⟨z,rfl⟩ := onto y hy
    exact ⟨z,(mem z).mpr hy,rfl⟩
  have hc := card_bij (fun z _ => e z) m i b
  have h := sum_bij (f := fun z => f (e z)) (g := f) (fun z _ => e z) m i b (fun _ _ => rfl)
  rw [hc,h]

variable {o : Ω → I} {fine : Two.Pair n → Ω → J} {x : Ω}

omit [DecidableEq I] in
lemma Slice.inner (s : Slice o fine x) (p : Two.Pair n) (z : Two.Table s.c s.r) (f : Ω → ℝ) :
    cond (fine p) f (s.embed z) = cond (Two.seen p) (fun u => f (s.embed u)) z := by
  apply avg_bij _ _ s.embed s.inj
  · intro u
    simp only [block,mem_filter,mem_univ,true_and]
    exact (s.fibers p u z).symm
  · intro y hy
    exact (s.image y).mp ((s.sub p _ _ (mem_filter.mp hy).2).trans
      ((s.image _).mpr ⟨z,rfl⟩))

omit [DecidableEq J] in
lemma Slice.avg (s : Slice o fine x) [Nonempty (Two.Table s.c s.r)] (f : Ω → ℝ) :
    cond o f x = (uniform _).E (fun u => f (s.embed u)) := by
  have h := avg_bij univ (block o x) s.embed s.inj
    (fun z => iff_of_true (mem_univ _) (mem_filter.mpr ⟨mem_univ _,(s.image _).mpr ⟨z,rfl⟩⟩))
    (fun y hy => (s.image y).mp (mem_filter.mp hy).2) f
  rw [card_univ] at h
  exact h

variable [Nonempty Ω]
lemma cond_mass (O : Ω → I) (f : Ω → ℝ) :
    (uniform Ω).E (cond O f) = (uniform Ω).E f := by
  simpa only [mul_one] using (cond_pull O f (fun _ => 1) (fun _ _ _ => rfl)).symm

def phi (f : Ω → ℝ) : Ω → ℝ := fun y => f y * log (f y)

lemma Ent.loss (O : Ω → I) (f : Ω → ℝ) : Ent f - Ent (cond O f) =
    (uniform Ω).E (fun y => phi f y - phi (cond O f) y) := by
  rw [Ent,Ent,cond_mass,Law.minus]
  unfold H phi
  ring

omit [Nonempty Ω] in
lemma Slice.loss (s : Slice o fine x) [Nonempty (Two.Table s.c s.r)]
    (p : Two.Pair n) (f : Ω → ℝ) :
    Ent (fun u => f (s.embed u)) - Ent (cond (Two.seen p) (fun u => f (s.embed u))) =
    cond o (fun y => phi f y - phi (cond (fine p) f) y) x := by
  rw [Ent.loss,s.avg]
  simp only [phi,s.inner]

omit [Nonempty Ω] in
theorem Slice.pointwise (s : Slice o fine x) (hn : 2 ≤ n)
    {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y) :
    cond o (phi f) x - phi (cond o f) x ≤
    ∑ p, cond o (fun y => phi f y - phi (cond (fine p) f) y) x := by
  obtain ⟨u,_⟩ := (s.image x).mp rfl
  letI : Nonempty (Two.Table s.c s.r) := ⟨u⟩
  have h := two_rows (c := s.c) (r := s.r) hn (f := fun z => f (s.embed z)) (fun _ => hf _)
  simp_rw [s.loss] at h
  rw [s.avg]
  change _ - cond o f x * log (cond o f x) ≤ _
  rw [s.avg f]
  exact h

theorem slice_factor (hn : 2 ≤ n) (s : ∀ y, Slice o fine y)
    {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y) :
    Ent f - Ent (cond o f) ≤ ∑ p, (Ent f - Ent (cond (fine p) f)) := by
  let μ := uniform Ω
  let g := fun p y => phi f y - phi (cond (fine p) f) y
  have h : μ.E (fun y => cond o (phi f) y - phi (cond o f) y) ≤
      μ.E (∑ p, cond o (g p)) :=
    μ.mono (fun y => by rw [Finset.sum_apply]; exact (s y).pointwise hn hf)
  rw [Law.minus,map_sum] at h
  unfold μ at h
  simp_rw [cond_mass] at h
  rw [Ent.loss,Law.minus]
  simp_rw [Ent.loss]
  exact h

/-- The only inputs beyond the local product comparison are the row metric
separation at zero and the exact identifications of the finite fibers. -/
theorem three_rectangles (O : R → Ω → I) (d : R → Ω → Ω → ℕ)
    (fine : R → Two.Pair n → Ω → J) (hn : 2 ≤ n)
    (s : ∀ i x, Slice (O i) (fine i) x) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hzero : ∀ i x y, d i x y = 0 → O i x = O i y) (hcomp : Comparison O d c)
    {f : Ω → ℝ} (hf : ∀ y, 0 ≤ f y) :
    c/6 * Ent f ≤ ∑ i, ∑ p, (Ent f - Ent (cond (fine i p) f)) :=
  (three_rows_boundary O d hc hc' hzero hcomp hf).trans
    (sum_le_sum fun i _ => slice_factor hn (s i) hf)
end RectangleBath
