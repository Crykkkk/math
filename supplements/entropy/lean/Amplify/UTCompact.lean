import Amplify.UTTraceOps

/-! The numerical trace constraints have a closed projection. We use one
compact interval for every coordinate. Unconstrained coordinates can be
set to zero, even for an arbitrarily long unused stack. -/
noncomputable section
namespace Amplify.U.Trace
open Classical Finset
variable {Q A I : Type} {T : Table Q A I}

abbrev Vector (Q A : Type) := Bool → ℤ → Q → Stacks A → ℝ
abbrev Cube (Q A : Type) := Bool → ℤ → Q → Stacks A → Set.Icc (0:ℝ) 1

def unpack (F : ℝ) (v : Cube Q A) : Vector Q A :=
  fun b z a s => (F+1) * (v b z a s : ℝ)

/-- A closed collection of constraints, with no existential quantifiers. -/
def Checks (T : Table Q A I) (δ F : ℝ) (x : Q → ℝ) (N : ℕ) (d : Vector Q A) : Prop :=
  (∀ b z a s, Fits N b z s → 0 ≤ d b z a s ∧ d b z a s ≤ F) ∧
  (∀ a, d false 0 a (fun _ => []) = x a) ∧
  (∀ z s, s false = [] → Fits N true z s →
    d false z T.entry s ≤ d true z T.entry s + 3*δ) ∧
  (∀ (i : I) z s t, (T.rule i).Updates s t → Fits N (T.rule i).both z s →
    -(N:ℤ) ≤ (T.rule i).dest z → (T.rule i).dest z ≤ N →
    (∑ a, d (T.rule i).both z ((T.rule i).old a) s) ≤
      (∑ j, d (T.rule i).both ((T.rule i).dest z) ((T.rule i).new j) t) +
      ((T.rule i).span s:ℝ) * (4096*δ))

variable {δ F : ℝ} {x : Q → ℝ} {N : ℕ}

def pack (p : Trace T δ F x N) (hf : 0 ≤ F) : Cube Q A := fun b z a s =>
  if h : Fits N b z s then
    ⟨p.d b z a s / (F+1),div_nonneg (p.bounds b z a s h).1 (by linarith),
      (div_le_one (by linarith : 0 < F+1)).mpr ((p.bounds b z a s h).2.trans (by linarith))⟩
  else ⟨0,le_rfl,zero_le_one⟩

theorem unpack_pack (p : Trace T δ F x N) (hf : 0 ≤ F)
    (b z a s) (h : Fits N b z s) : unpack F (pack p hf) b z a s = p.d b z a s := by
  simp only [unpack,pack,dif_pos h]
  exact mul_div_cancel₀ _ (by linarith : F+1 ≠ 0)

theorem packed_checks (p : Trace T δ F x N) (hf : 0 ≤ F) :
    Checks T δ F x N (unpack F (pack p hf)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b z a s h
    rw [unpack_pack p hf b z a s h]
    exact p.bounds b z a s h
  · intro a
    rw [unpack_pack p hf _ _ a _ (Fits.empty N false), p.read]
  · intro z s e h
    rw [unpack_pack p hf _ _ _ _ h.right,unpack_pack p hf _ _ _ _ h]
    exact p.entry z s e h
  · intro i z s t u h l r
    simp only [fun a => unpack_pack p hf _ _ a _ h,fun a => unpack_pack p hf _ _ a _ (u.fits h l r)]
    exact p.step i z s t u h l r

def ofChecks {d : Vector Q A} (h : Checks T δ F x N d) : Trace T δ F x N :=
  ⟨d,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

section Closed
variable {X : Type} [TopologicalSpace X]

private theorem closedAll {J : Sort*} {f : J → X → Prop}
    (p : ∀ j, IsClosed {v | f j v}) : IsClosed {v | ∀ j, f j v} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter p

private theorem closedAnd {f g : X → Prop}
    (p : IsClosed {v | f v}) (q : IsClosed {v | g v}) :
    IsClosed {v | f v ∧ g v} := by
  rw [Set.setOf_and]
  exact p.inter q

theorem isClosed_checks (T : Table Q A I) (N : ℕ) {e f : X → ℝ}
    {a : X → Q → ℝ} {d : X → Vector Q A}
    (he : Continuous e) (hf : Continuous f) (ha : ∀ q, Continuous (fun v => a v q))
    (hd : ∀ b z q s, Continuous (fun v => d v b z q s)) :
    IsClosed {v | Checks T (e v) (f v) (a v) N (d v)} := by
  unfold Checks
  refine closedAnd ?_ (closedAnd ?_ (closedAnd ?_ ?_))
  · refine closedAll (fun b => closedAll (fun z => closedAll (fun q =>
      closedAll (fun s => closedAll (fun _ => ?_)))))
    exact closedAnd (isClosed_le continuous_const (hd b z q s)) (isClosed_le (hd b z q s) hf)
  · exact closedAll (fun q => isClosed_eq (hd _ _ q _) (ha q))
  · refine closedAll (fun z => closedAll (fun s => closedAll (fun _ => closedAll (fun _ => ?_))))
    exact isClosed_le (hd _ _ _ _) ((hd _ _ _ _).add (continuous_const.mul he))
  · refine closedAll (fun i => closedAll (fun z => closedAll (fun s => closedAll (fun t =>
      closedAll (fun _ => closedAll (fun _ => closedAll (fun _ => closedAll (fun _ => ?_))))))))
    refine isClosed_le ?_ (Continuous.add ?_ (continuous_const.mul (continuous_const.mul he)))
    · exact continuous_finset_sum _ (fun _ _ => hd _ _ _ _)
    · exact continuous_finset_sum _ (fun _ _ => hd _ _ _ _)

theorem continuous_unpack {f : X → ℝ} (hf : Continuous f) (b z q s) :
    Continuous (fun v : X × Cube Q A => unpack (f v.1) v.2 b z q s) := by
  unfold unpack
  exact ((hf.comp continuous_fst).add continuous_const).mul
    (continuous_subtype_val.comp ((continuous_apply s).comp ((continuous_apply q).comp
      ((continuous_apply z).comp ((continuous_apply b).comp continuous_snd)))))

theorem isClosed_exists (T : Table Q A I) (N : ℕ) {e f : X → ℝ}
    {a : X → Q → ℝ} (he : Continuous e) (hf : Continuous f) (ha : ∀ q, Continuous (fun v => a v q)) :
    IsClosed {v | 0 ≤ f v ∧ Nonempty (Trace T (e v) (f v) (a v) N)} := by
  let P := {p : X × Cube Q A | Checks T (e p.1) (f p.1) (a p.1) N (unpack (f p.1) p.2)}
  have closedP : IsClosed P := isClosed_checks T N (he.comp continuous_fst)
    (hf.comp continuous_fst) (fun q => (ha q).comp continuous_fst) (continuous_unpack hf)
  have eq : {v | 0 ≤ f v ∧ Nonempty (Trace T (e v) (f v) (a v) N)} =
      {v | 0 ≤ f v} ∩ Prod.fst '' P := by
    ext v
    constructor
    · rintro ⟨h,⟨w⟩⟩
      exact ⟨h,⟨(v,pack w h),packed_checks w h,rfl⟩⟩
    · rintro ⟨h,⟨⟨w,p⟩,hw,rfl⟩⟩
      exact ⟨h,⟨ofChecks hw⟩⟩
  rw [eq]
  exact (isClosed_le continuous_const hf).inter (isClosedMap_fst_of_compactSpace P closedP)

end Closed
end Amplify.U.Trace
