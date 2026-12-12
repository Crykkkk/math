import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Quantum
import Mathlib.Analysis.Matrix.PosDef

/-! # The matrix step for quantum enumerators

We use finite complex matrices, with no hypothesis on the rate, purity or
additivity of the code. The auxiliary basis data in `Frame` are all proved for the concrete
tensor matrices in `pauli_frame`.
-/

noncomputable section

open Matrix
open scoped Matrix ComplexOrder

namespace QuantumLP.Pauli

variable {ι : Type*} [Fintype ι] {n : ℕ}

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
def tr (P : Mat ι) : ℝ := P.trace.re

structure Projector (P : Mat ι) : Prop where
  herm : Pᴴ = P
  idem : P * P = P

variable {P E R : Mat ι}

theorem tr_smul (x : ℝ) (A : Mat ι) : tr (x • A) = x * tr A := by
  unfold tr
  rw [trace_smul, Complex.smul_re, smul_eq_mul]

theorem tr_sub (A B : Mat ι) : tr (A - B) = tr A - tr B := by
  unfold tr
  rw [trace_sub, Complex.sub_re]

theorem hs_nonneg (L : Mat ι) : 0 ≤ tr (Lᴴ * L) :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self L).trace_nonneg).1

theorem hs_zero (L : Mat ι) : tr (Lᴴ * L) = 0 ↔ L = 0 := by
  constructor
  · intro e
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    apply Complex.ext
    · exact e
    · exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self L).trace_nonneg).2.symm
  · rintro rfl
    simp [tr]

namespace Projector

variable (p : Projector P)
include p

theorem trace_compress (A : Mat ι) : tr (P*A*P) = tr (P*A) := by
  unfold tr
  rw [trace_mul_cycle, p.idem]

theorem conjugated_nonneg (r : Projector R) (e : Eᴴ = E) :
    0 ≤ tr (P*(E*R*E)) := by
  have h := hs_nonneg (R*E*P)
  rw [conjTranspose_mul, conjTranspose_mul, r.herm, p.herm, e,
      ← mul_assoc P E R, ← mul_assoc _ (R*E) P, ← mul_assoc _ R E,
      mul_assoc (P*E) R R, r.idem, mul_assoc P E R, mul_assoc P (E*R) E, p.trace_compress] at h
  simpa only [mul_assoc] using h

theorem variance_identity (e : Eᴴ = E) (a : ℝ) :
    tr ((P*E*P-a • P)ᴴ * (P*E*P-a • P)) =
      tr (P*(E*P*E)) - 2*a*tr (P*E) + a^2*tr P := by
  have ep : (P*E*P)ᴴ = P*E*P := by
    rw [conjTranspose_mul, conjTranspose_mul, p.herm, e, ← mul_assoc]
  have right : P*E*P*P = P*E*P := by rw [mul_assoc, p.idem]
  have left : P*(P*E*P) = P*E*P := by rw [← mul_assoc, ← mul_assoc, p.idem]
  have square : tr (P*E*P*(P*E*P)) = tr (P*(E*P*E)) := by
    rw [← mul_assoc _ (P*E) P, ← mul_assoc _ P E, right,
        mul_assoc P E P, mul_assoc P (E*P) E, p.trace_compress]
  rw [conjTranspose_sub, ep, conjTranspose_smul, p.herm, star_trivial,
      sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, right, left, p.idem]
  simp only [tr_sub, tr_smul, p.trace_compress, square]
  ring

theorem variance (e : Eᴴ = E) (h : 0 < tr P) :
    tr (P*E)^2 / tr P^2 ≤ tr (P*(E*P*E)) / tr P ∧
    (tr (P*E)^2 / tr P^2 = tr (P*(E*P*E)) / tr P ↔
      P*E*P = (tr (P*E)/tr P) • P) := by
  let a := tr (P*E)/tr P
  let L := P*E*P-a • P
  have eqn : tr (P*(E*P*E))/tr P - tr (P*E)^2/tr P^2 = tr (Lᴴ * L)/tr P := by
    dsimp only [L,a]
    rw [p.variance_identity e]
    field_simp
    ring
  constructor
  · exact sub_nonneg.mp (eqn.symm ▸ div_nonneg (hs_nonneg L) h.le)
  · rw [eq_comm, ← sub_eq_zero, eqn, div_eq_zero_iff, or_iff_left h.ne', hs_zero]
    exact sub_eq_zero

end Projector

def transposeSign (i : Letter) : ℝ := if i = 2 then -1 else 1
def sigma (u v : Word n) := ∏ i, commSign (u i) (v i)
def allY (n : ℕ) : Word n := fun _ => 2

theorem flip_sign (v : Word n) :
    (∏ i, transposeSign (v i)) * sigma (allY n) v = (-1 : ℝ)^wt v := by
  have site : ∀ j : Letter, transposeSign j * commSign 2 j = if j = 0 then 1 else -1 := by
    intro j
    fin_cases j <;> simp +decide [transposeSign, commSign]
  unfold sigma allY wt
  rw [← Finset.prod_mul_distrib]
  simp_rw [site]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul]

theorem trace_real (p : Pᴴ = P) (e : Eᴴ = E) :
    (tr (P*E) : ℂ) = (P*E).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (P*E).trace = (P*E).trace
  rw [← trace_conjTranspose, conjTranspose_mul, p, e, trace_mul_comm]

variable [DecidableEq ι]

/-- Standard identities for a Pauli basis. All six conditions concern the
basis alone and are independent of the code projector. -/
structure Frame (F : Word n → Mat ι) : Prop where
  identity : F (fun _ => 0) = 1
  herm : ∀ u, (F u)ᴴ = F u
  conjugate : ∀ u v, F u * F v * F u = sigma u v • F v
  trans : ∀ v, (F v)ᵀ = (∏ i, transposeSign (v i)) • F v
  orth : ∀ u v, (F u * F v).trace = if u = v then (2 : ℂ)^n else 0
  span : ∀ A : Mat ι, ∃ c : Word n → ℂ, A = ∑ v, c v • F v

def spin (F : Word n → Mat ι) (P : Mat ι) := F (allY n) * Pᵀ * F (allY n)

namespace Frame
variable {F : Word n → Mat ι} (f : Frame F)
include f

theorem involution (u : Word n) : F u * F u = 1 := by
  have h := f.conjugate u (fun _ => 0)
  simpa [f.identity, sigma, commSign] using h

theorem expansion (p : Projector P) :
    P = ∑ v, (tr (P*F v) / (2 : ℝ)^n) • F v := by
  obtain ⟨c,hc⟩ := f.span P
  have hcoeff (v : Word n) : ((tr (P*F v) / (2 : ℝ)^n : ℝ) : ℂ) = c v := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, trace_real p.herm (f.herm v)]
    norm_num only [Complex.ofReal_ofNat]
    rw [hc, Finset.sum_mul, trace_sum]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, f.orth, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))
  refine hc.trans ?_
  apply Finset.sum_congr rfl
  intro v _
  rw [← hcoeff v]
  ext i j
  rfl

theorem spin_projector (p : Projector P) : Projector (spin F P) := by
  have e : (Pᵀ)ᴴ = Pᵀ := by
    rw [transpose_conjTranspose, ← conjTranspose_transpose, p.herm]
  have d : Pᵀ * Pᵀ = Pᵀ := by rw [← transpose_mul, p.idem]
  constructor
  · unfold spin
    rw [conjTranspose_mul, conjTranspose_mul, f.herm, e, ← mul_assoc]
  · unfold spin
    rw [← mul_assoc _ (_ * _) _, ← mul_assoc _ _ Pᵀ, mul_assoc (_ * Pᵀ) _ _,
        f.involution, mul_one, mul_assoc _ Pᵀ Pᵀ, d]

theorem spin_expansion (p : Projector P) :
    spin F P = ∑ v, ((-1 : ℝ)^wt v * (tr (P*F v) / (2 : ℝ)^n)) • F v := by
  unfold spin
  conv_lhs => rw [f.expansion p, transpose_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [transpose_smul, f.trans, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, f.conjugate, smul_smul, smul_smul, ← flip_sign v]
  congr 1
  ring


theorem channel (A B : Mat ι) (u : Word n) (c : Word n → ℝ)
    (exp : B = ∑ v, c v • F v) :
    tr (A*(F u*B*F u)) = ∑ v, c v * sigma u v * tr (A*F v) := by
  rw [exp, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  unfold tr
  rw [trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.mul_smul, Matrix.smul_mul, f.conjugate, smul_smul, Matrix.mul_smul,
      trace_smul, Complex.smul_re, smul_eq_mul]

end Frame

def coeffA (F : Word n → Mat ι) (P : Mat ι) (v : Word n) :=
  tr (P*F v)^2 / tr P^2

def coeffB (F : Word n → Mat ι) (P : Mat ι) (v : Word n) :=
  tr (P*(F v*P*F v)) / tr P

def coeffS (F : Word n → Mat ι) (P : Mat ι) (v : Word n) :=
  tr (P*(F v*spin F P*F v)) / tr P^2

omit [DecidableEq ι] in
theorem fourier_normalization (u v : Word n) :
    (∏ i, commSign (u i) (v i) / 2) = sigma u v / (2 : ℝ)^n := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

namespace Frame
variable {F : Word n → Mat ι} (f : Frame F) (p : Projector P)
include f p

theorem commutation_sum (h : 0 < tr P) (u : Word n) :
    coeffB F P u = tr P * fourier (coeffA F P) u := by
  unfold coeffB fourier
  rw [f.channel P P u _ (f.expansion p), Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [fourier_normalization]
  unfold coeffA
  field_simp

theorem spin_sum (h : 0 < tr P) (u : Word n) :
    coeffS F P u = fourier (flip (coeffA F P)) u := by
  unfold coeffS fourier
  rw [f.channel P (spin F P) u _ (f.spin_expansion p), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [fourier_normalization]
  unfold flip coeffA
  field_simp

theorem inputs (h : 1 < tr P) :
    coeffA F P (fun _ => 0) = 1 ∧ coeffB F P (fun _ => 0) = 1 ∧
    (∀ u, 0 ≤ coeffA F P u) ∧ (∀ u, coeffA F P u ≤ coeffB F P u) ∧
    (∀ u, 0 ≤ coeffS F P u) := by
  have hp : 0 < tr P := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold coeffA
    rw [f.identity, mul_one, div_self (pow_ne_zero _ hp.ne')]
  · unfold coeffB
    rw [f.identity, one_mul, mul_one, p.idem, div_self hp.ne']
  · exact fun u => div_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact fun u => (p.variance (f.herm u) hp).1
  · exact fun u => div_nonneg (p.conjugated_nonneg (f.spin_projector p) (f.herm u)) (sq_nonneg _)

/-- The real LP follows from a complex Hermitian projector. -/
theorem feasible (h : 1 < tr P) :
    Feasible n (tr P) (aggregate (coeffA F P)) (aggregate (coeffB F P))
      (aggregate (coeffS F P)) := by
  obtain ⟨a,b,c,d,e⟩ := f.inputs p h
  exact toFeasible h a b c d e (f.commutation_sum p (by linarith)) (f.spin_sum p (by linarith))

/-- The actual signed-weight transforms of the variance enumerator. -/
theorem projector_signs (h : 1 < tr P) :
    let w := residual (coeffA F P) (coeffB F P)
    let G := aggregate w
    let Q := aggregate (fourier w)
    let Z := aggregate (fourier (flip w))
    (∃ i, i ≤ n ∧ G i ≠ 0) ∧
      ∀ i, i ≤ n → 0 ≤ G i ∧ 0 ≤ Q i + G i/tr P ∧
        (G i = 0 → 0 ≤ Q i) ∧ (-1 : ℝ)^(n+i)*Z i = |Z i| := by
  obtain ⟨a,b,c,d,e⟩ := f.inputs p h
  exact signs h a b c d e (f.commutation_sum p (by linarith)) (f.spin_sum p (by linarith))

end Frame
/-! ## Concrete matrices on n qubits -/

abbrev Bit := Fin 2
abbrev Bits (n : ℕ) := Fin n → Bit

def site (u : Letter) : Mat Bit := Matrix.of fun i j =>
  if u = 0 then (if i = j then 1 else 0)
  else if u = 1 then (if i = j then 0 else 1)
  else if u = 2 then (if i = j then 0 else if i = 0 then -Complex.I else Complex.I)
  else if i = j then (if i = 0 then 1 else -1) else 0

theorem site_herm (u : Letter) : (site u)ᴴ = site u := by
  ext i j
  fin_cases u <;> fin_cases i <;> fin_cases j <;>
    simp +decide [conjTranspose_apply, site]

theorem site_trans (u : Letter) : (site u)ᵀ = transposeSign u • site u := by
  ext i j
  fin_cases u <;> fin_cases i <;> fin_cases j <;>
    simp +decide [transposeSign, site]

set_option maxHeartbeats 2000000 in
theorem site_conjugate (u v : Letter) :
    site u * site v * site u = commSign u v • site v := by
  ext i j
  fin_cases u <;> fin_cases v <;> fin_cases i <;> fin_cases j <;>
    simp +decide [commSign, mul_apply, Fin.sum_univ_two, site, Complex.I_mul_I]

theorem site_orth (u v : Letter) :
    (site u * site v).trace = if u = v then 2 else 0 := by
  fin_cases u <;> fin_cases v <;>
    simp +decide [trace, diag_apply, mul_apply, Fin.sum_univ_two, site, Complex.I_mul_I] <;> ring

def tensor (A : Fin n → Mat Bit) : Mat (Bits n) := Matrix.of fun i j => ∏ k, A k (i k) (j k)
def pauli (u : Word n) : Mat (Bits n) := tensor (fun k => site (u k))

theorem tensor_mul (A B : Fin n → Mat Bit) :
    tensor A * tensor B = tensor (fun k => A k * B k) := by
  ext i j
  simp only [mul_apply, tensor, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Bit)
    (fun k t => A k (i k) t * B k t (j k))).symm

theorem tensor_trace (A : Fin n → Mat Bit) :
    (tensor A).trace = ∏ k, (A k).trace := by
  simp only [trace, diag_apply, tensor, of_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Bit) (fun k t => A k t t)).symm

theorem tensor_scale (A : Fin n → Mat Bit) (r : Fin n → ℝ) :
    tensor (fun k => r k • A k) = (∏ k, r k) • tensor A := by
  ext i j
  simp only [tensor, of_apply, smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
    Complex.ofReal_prod]

theorem pauli_orth (u v : Word n) :
    (pauli u * pauli v).trace = if u = v then (2 : ℂ)^n else 0 := by
  unfold pauli
  rw [tensor_mul, tensor_trace]
  simp_rw [site_orth]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem pauli_span (M : Mat (Bits n)) : ∃ c : Word n → ℂ, M = ∑ v, c v • pauli v := by
  have li : LinearIndependent ℂ (pauli (n := n)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    have ht := congrArg (fun m : Mat (Bits n) => (m * pauli v).trace) hc
    simp only [Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul,
      pauli_orth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      zero_mul, trace_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (by norm_num))
  have card : Fintype.card (Word n) = Module.finrank ℂ (Mat (Bits n)) := by
    simp [Word, Bits, Letter, Bit, Mat, Module.finrank_matrix, ← mul_pow]
  have hm : M ∈ Submodule.span ℂ (Set.range (pauli (n := n))) := by
    rw [li.span_eq_top_of_card_eq_finrank card]
    exact Submodule.mem_top
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  exact ⟨c,h.symm⟩


theorem pauli_frame (n : ℕ) : Frame (pauli (n := n)) := by
  refine ⟨?_, ?_, ?_, ?_, pauli_orth, pauli_span⟩
  · ext i j
    simp only [pauli, tensor, of_apply, site, if_true, one_apply]
    rw [Finset.prod_ite_zero]
    simp [funext_iff]
  · intro u
    ext i j
    simp only [pauli, tensor, conjTranspose_apply, of_apply, star_prod]
    apply Finset.prod_congr rfl
    intro k _
    exact congrArg (fun m : Mat Bit => m (i k) (j k)) (site_herm (u k))
  · intro u v
    unfold pauli sigma
    rw [tensor_mul, tensor_mul]
    simp_rw [site_conjugate]
    exact tensor_scale _ _
  · intro v
    have t : (pauli v)ᵀ = tensor (fun k => (site (v k))ᵀ) := by rfl
    rw [t]
    simp_rw [site_trans]
    exact tensor_scale _ _

omit [DecidableEq ι] in
/-- Scalar compression with a complex, initially unrestricted scalar. -/
theorem scalar_compression (p : Projector P) (hp : 0 < tr P) (e : Eᴴ = E) :
    P*E*P = (tr (P*E)/tr P) • P ↔ ∃ c : ℂ, P*E*P = c • P := by
  constructor
  · intro h
    exact ⟨((tr (P*E)/tr P : ℝ) : ℂ), h⟩
  · rintro ⟨c,h⟩
    have z : ((tr P : ℝ) : ℂ) = P.trace := by
      apply Complex.conj_eq_iff_re.mp
      change star P.trace = P.trace
      rw [← trace_conjTranspose, p.herm]
    have eq : ((tr (P*E)/tr P : ℝ) : ℂ) = c := by
      rw [Complex.ofReal_div, div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne'),
        z, trace_real p.herm e]
      have ht := congrArg Matrix.trace h
      rw [trace_mul_cycle, p.idem, trace_smul, smul_eq_mul] at ht
      exact ht
    rw [h, ← eq]
    rfl

variable {proj : Mat (Bits n)}

theorem weight_zero_iff (p : Projector proj) (h : 1 < tr proj) (j : ℕ) :
    aggregate (residual (coeffA pauli proj) (coeffB pauli proj)) j = 0 ↔
      ∀ u : Word n, wt u = j → ∃ c : ℂ, proj*pauli u*proj = c • proj := by
  have hp : 0 < tr proj := by linarith
  have v := fun u => p.variance ((pauli_frame n).herm u) hp
  have w (u : Word n) : 0 ≤ residual (coeffA pauli proj) (coeffB pauli proj) u :=
    sub_nonneg.mpr (v u).1
  have e (u : Word n) : residual (coeffA pauli proj) (coeffB pauli proj) u = 0 ↔
      ∃ c : ℂ, proj*pauli u*proj = c • proj := by
    rw [← scalar_compression p hp ((pauli_frame n).herm u), ← (v u).2]
    unfold residual coeffA coeffB
    rw [sub_eq_zero, eq_comm]
  unfold aggregate
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ => w u)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]

/-- Every Hermitian idempotent of trace above one on n qubits gives
the stated feasible real LP. There are no Pauli basis hypotheses here. -/
theorem quantum_feasible (p : Projector proj) (h : 1 < tr proj) :
    Feasible n (tr proj) (aggregate (coeffA pauli proj)) (aggregate (coeffB pauli proj))
      (aggregate (coeffS pauli proj)) := (pauli_frame n).feasible p h

/-- The signs, including the alternating shadow condition, for the concrete
tensor product Paulis on an arbitrary complex code projector. -/
theorem quantum_signs (p : Projector proj) (h : 1 < tr proj) :
    let w := residual (coeffA pauli proj) (coeffB pauli proj)
    let G := aggregate w
    let Q := aggregate (fourier w)
    let Z := aggregate (fourier (flip w))
    (∃ i, i ≤ n ∧ G i ≠ 0) ∧
      ∀ i, i ≤ n → 0 ≤ G i ∧ 0 ≤ Q i + G i/tr proj ∧
        (G i = 0 → 0 ≤ Q i) ∧ (-1 : ℝ)^(n+i)*Z i = |Z i| :=
  (pauli_frame n).projector_signs p h

theorem Projector.trace_rank (p : Projector P) : tr P = (P.rank : ℝ) := by
  have hp : LinearMap.IsProj (LinearMap.range P.toLin') P.toLin' := by
    apply (LinearMap.isProj_range_iff_isIdempotentElem _).mpr
    change P.toLin' * P.toLin' = P.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, p.idem]
  unfold tr
  rw [← Matrix.trace_toLin'_eq, hp.trace, Complex.natCast_re]
  rfl

/-- Arbitrary rank-K projector, including the exact distance criterion. -/
theorem quantum_code (p : Projector proj) (K : ℕ) (hdim : proj.rank = K) (hk : 2 ≤ K) :
    Feasible n K (aggregate (coeffA pauli proj)) (aggregate (coeffB pauli proj))
      (aggregate (coeffS pauli proj)) ∧
    ∀ j, aggregate (residual (coeffA pauli proj) (coeffB pauli proj)) j = 0 ↔
      ∀ u : Word n, wt u = j → ∃ c : ℂ, proj*pauli u*proj = c • proj := by
  have e : tr proj = (K : ℝ) := by rw [p.trace_rank, hdim]
  have h : 1 < tr proj := by
    rw [e]
    exact_mod_cast (show 1 < K from hk)
  exact ⟨e ▸ quantum_feasible p h, weight_zero_iff p h⟩

#print axioms Projector.trace_rank
#print axioms quantum_code
#print axioms Projector.variance
#print axioms Projector.conjugated_nonneg
#print axioms Frame.expansion
#print axioms Frame.spin_projector
#print axioms Frame.spin_expansion
#print axioms Frame.commutation_sum
#print axioms Frame.spin_sum
#print axioms pauli_frame
#print axioms weight_zero_iff
#print axioms quantum_feasible
#print axioms quantum_signs
end QuantumLP.Pauli
