import Amplify.UMSection
import Amplify.UCUniversal

/-! Joint normalization of the direct compact construction. The Shannon
identities, upper inclusion and limit argument are independent of the
implementation of the finite extensions by padding with coordinates. -/
noncomputable section
namespace Amplify.U.Named
open Classical Finset Stream Filter Topology

section
variable {L J : Type} [SemilatticeSup L] [OrderBot L] {h : L → ℝ}
variable (sh : Shannon h)
include sh

theorem read_sum (s : Finset J) (X D : J → L) (ind : tc h s X = 0)
    (fd : ∀ j ∈ s, condH h (D j) (X j) = 0) :
    ∑ j ∈ s, condH h (X j) (D j) = condH h (s.sup X) (s.sup D) := by
  let F := fun j => X j ⊔ D j
  have hi : tc h s F ≤ 0 :=
    (sh.tc_grow s X D).trans (by rw [ind, sum_eq_zero fd, add_zero])
  have hd := (sh.tc_mono (s:=s) (g:=F) (f:=D) (fun j _ => le_sup_right)).trans hi
  have z := le_antisymm hi (sh.tc_nonneg s F)
  have w := le_antisymm hd (sh.tc_nonneg s D)
  unfold F tc at z
  rw [sup_pair] at z
  unfold tc at w
  unfold condH
  rw [sum_sub_distrib]
  linarith only [z,w]

theorem supplement {B D Y : L} (obs : condH h D B = 0) (funY : condH h Y B = 0)
    (ind : mi h Y D = 0) (recover : condH h B (Y ⊔ D) = 0) :
    h Y = condH h B D := by
  have eq := le_antisymm ((sh.csub Y D B).trans (by rw [obs,funY,add_zero]))
    (sh.condH_nonneg (Y ⊔ D) B)
  unfold condH at *
  unfold mi at ind
  rw [sup_comm (Y ⊔ D) B] at eq
  rw [sup_comm D B] at obs
  linarith

omit [OrderBot L] sh in
theorem triangle {x y z : L} (ix : mi h x z = 0) (iy : mi h y z = 0)
    (fx : condH h x (y ⊔ z) = 0) (fy : condH h y (x ⊔ z) = 0) : h x = h y := by
  unfold condH at fx fy
  unfold mi at ix iy
  rw [sup_left_comm] at fy
  linarith

omit sh in
theorem blocks {s : Finset J} {W : J → L} {E : L} (i : J)
    (ind : tc h s W = 0) (cap : s.sup W ≤ E) (full : condH h E (s.sup W) = 0)
    (links : ∀ j ∈ s, j ≠ i → ∃ z, mi h (W i) z = 0 ∧ mi h (W j) z = 0 ∧
      condH h (W i) (W j ⊔ z) = 0 ∧ condH h (W j) (W i ⊔ z) = 0) :
    h E = s.card * h (W i) := by
  have he : ∑ j ∈ s, h (W j) = ∑ _j ∈ s, h (W i) := by
    apply sum_congr rfl
    intro j hj
    by_cases e : j = i
    · rw [e]
    obtain ⟨_,a,b,c,d⟩ := links j hj e
    exact (triangle a b c d).symm
  unfold condH at full
  rw [sup_of_le_left cap] at full
  unfold tc at ind
  rw [he,sum_const,nsmul_eq_mul] at ind
  linarith
end

section
variable {Q A J : Type} [Fintype Q] [Fintype A] [Fintype J]
set_option synthInstance.maxSize 2048

theorem upper (d : Dev Q A J) {g : Profile (Key (table d))}
    (m : g ∈ admissible _) (z : eval (defect (table d)) g = 0)
    {C : ℝ} (pos : 0 ≤ C) (mass : C * eval (readRow (table d) (Stream.read d none)) g = 1)
    {y : J → ℝ} (obs : ∀ j, y j = eval (readRow (table d) (Stream.read d (some j))) g) :
    C • y ∈ convexHull ℝ (Body d.accepts) := by
  have scaled : C • g ∈ admissible _ := by
    rcases m with h | ⟨k,f,h⟩
    · exact Or.inl (closedCone.scale pos h)
    · exact Or.inr ⟨k,f,closedCone.scale pos h⟩
  have hm := upper_mem d scaled (by rw [eval_on_smul,z,mul_zero])
    (by rw [eval_on_smul,mass])
  simp only [eval_on_smul] at hm
  rw [funext obs]
  exact hm
end

/-- A compact set of padded profiles includes the limit with exact zero
cost as soon as the truncated witnesses have vanishing cost. -/
theorem padded_limit {K J : Type} [Fintype K] {S : Set (Profile K)} (compact : IsCompact S)
    (p : Form K) (Y : J → K) (x : J → ℝ) (g : ℕ → Profile K) (mem : ∀ n, g n ∈ S)
    (cost : Tendsto (fun n => eval p (g n)) atTop (𝓝 0))
    (coord : ∀ j, Tendsto (fun n => g n {Y j}) atTop (𝓝 (x j))) :
    ∃ h ∈ S, eval p h = 0 ∧ ∀ j, h {Y j} = x j := by
  obtain ⟨h,hh,φ,hφ,tend⟩ := compact.tendsto_subseq mem
  exact ⟨h,hh,tendsto_nhds_unique (((continuous_eval p).tendsto h).comp tend)
    (cost.comp hφ.tendsto_atTop),fun j =>
      tendsto_nhds_unique (((continuous_apply {Y j}).tendsto h).comp tend)
        ((coord j).comp hφ.tendsto_atTop)⟩

/-- Compact penalty limit for a bounded nonnegative observation. -/
theorem penalty_limit {X : Type} [TopologicalSpace X] {S : Set X} (hs : IsCompact S)
    {Y p : X → ℝ} (hy : Continuous Y) (hp : Continuous p)
    (nonneg : ∀ x ∈ S, 0 ≤ p x) (bound : ∀ x ∈ S, Y x ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (optimal : ∀ x ∈ S, p x = 0 → Y x ≤ a)
    {b : ℕ → ℝ} (lb : ∀ n, a ≤ b n)
    (maximizer : ∀ n, ∃ x ∈ S, b n = Y x - (n:ℝ)*p x) :
    Tendsto b atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε ep
  have cutoff : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, a+ε ≤ Y x → 1 < (n:ℝ)*p x := by
    let T := S ∩ {x | a+ε ≤ Y x}
    by_cases ht : T.Nonempty
    · have compact : IsCompact T := hs.inter_right (isClosed_le continuous_const hy)
      obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ht hp.continuousOn
      have hi : a+ε ≤ Y z := hz.2
      have pz := lt_of_le_of_ne (nonneg z hz.1) (by
        intro e
        linarith [optimal z hz.1 e.symm])
      obtain ⟨N,hN⟩ := exists_nat_gt (1 / p z)
      refine ⟨N,fun n hn x hx h => ?_⟩
      exact ((div_lt_iff₀ pz).mp hN).trans_le
        (mul_le_mul (by exact_mod_cast hn) (hmin (show x ∈ T from ⟨hx,h⟩)) pz.le (by positivity))
    · exact ⟨0,fun _ _ x hx h => False.elim (ht ⟨x,hx,h⟩)⟩
  obtain ⟨N,hN⟩ := cutoff
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨x,hx,e⟩ := maximizer n
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (lb n))]
  by_contra! h
  have pos : 0 ≤ (n:ℝ)*p x := mul_nonneg (by positivity) (nonneg x hx)
  have big := hN n hn x hx (by linarith)
  linarith [bound x hx, lb n]

open Select.Cert
open Nat.Partrec (Code)

theorem project {α : Type} [Primcodable α] {p : α × ℕ → Prop} (re : REPred p) :
    REPred (fun x => ∃ n, p (x,n)) := by
  obtain ⟨i,hi⟩ := indexAux p re
  let f := fun z : α × ℕ × ℕ =>
    Code.evaln z.2.2 (program i) (serial (z.1,z.2.1)) ≠ none
  have pr : PrimrecPred f := PrimrecPred.not (Primrec.eq.comp
    (Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.snd).pair (Primrec.const (program i))).pair
      (Primrec.encode.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))) (Primrec.const none))
  refine (exists_re pr).of_eq ?_
  intro x
  constructor
  · rintro ⟨⟨n,k⟩,hn⟩
    refine ⟨n,(hi _).mp ?_⟩
    cases e : Code.evaln k (program i) (serial (x,n)) with
    | none => exact False.elim (hn e)
    | some y => exact Part.dom_iff_mem.mpr ⟨y,Code.evaln_sound e⟩
  · rintro ⟨n,hn⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ((hi _).mpr hn)
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hy
    refine ⟨(n,k),?_⟩
    change Code.evaln k (program i) (serial (x,n)) ≠ none
    rw [Option.mem_def.mp hk]
    simp

/-- A uniformly enumerable strict lower cut (queried at q + 2^(-k))
and a non-enumerable limiting lower cut rule out a computable schedule.
The map q may for example read a pair of naturals as a nonnegative rational. -/
theorem no_modulus {α : Type} [Primcodable α] (q : α → ℝ) {a : ℝ} {b : ℕ → ℝ}
    (notLeft : ¬ REPred (fun i => q i < a))
    (uniform : REPred (fun z : (α × ℕ) × ℕ => q z.1.1 + (1/2:ℝ)^z.1.2 < b z.2))
    (lo : ∀ n, a ≤ b n) (N : ℕ → ℕ) (comp : Computable N) :
    ¬ ∀ k, b (N k) ≤ a + (1/2:ℝ)^k := by
  intro mod
  have cp : Computable (fun z : α × ℕ => (z,N z.2)) :=
    Computable.id.pair (comp.comp Computable.snd)
  have re : REPred (fun z : α × ℕ => q z.1 + (1/2:ℝ)^z.2 < b (N z.2)) :=
    Partrec.comp uniform cp
  apply notLeft
  refine (project re).of_eq ?_
  intro i
  constructor
  · rintro ⟨k,h⟩
    change q i + (1/2:ℝ)^k < b (N k) at h
    linarith [mod k]
  · intro h
    have t : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k,hk⟩ := (t.eventually (gt_mem_nhds (sub_pos.mpr h))).exists
    exact ⟨k,lt_of_lt_of_le (by linarith : q i + (1/2:ℝ)^k < a) (lo (N k))⟩

end Amplify.U.Named
