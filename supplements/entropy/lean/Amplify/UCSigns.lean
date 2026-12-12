import Amplify.FixImpl

/-!
Sign-stable fixed-variable hardness. We collect equal entropy sets before
testing the signs. A single primitive recursive padding avoids all roots
and initial changes of sign in the finitely many coefficient polynomials.
-/
noncomputable section
namespace Amplify.Fixed.Signs
open Finset CQ.Code.Curve

def leading (a z b : ℤ) : Prop := 0 < a ∨ a = 0 ∧ (0 < z ∨ z = 0 ∧ 0 < b)

theorem positive_of_top {a z b x : ℤ} (ha : 0 < a) (hx : z.natAbs + b.natAbs < x) :
    0 < x^2*a + x*z + b := by
  have hz : 0 < x+z := by omega
  have hb : 0 < x+b := by omega
  have hx' : 0 < x := by omega
  nlinarith only [hb,mul_nonneg (sq_nonneg x) (show 0 ≤ a-1 by omega),
    mul_nonneg hx'.le (show 0 ≤ x+z-1 by omega)]

theorem positive {a z b x : ℤ} (hx : z.natAbs + b.natAbs < x) :
    0 < x^2*a + x*z + b ↔ leading a z b := by
  unfold leading
  rcases lt_trichotomy 0 a with ha|ha|ha
  · exact iff_of_true (positive_of_top ha hx) (.inl ha)
  · subst a
    have hpos : 0 < x := by omega
    rcases lt_trichotomy 0 z with hz|hz|hz
    · refine iff_of_true ?_ (.inr ⟨rfl,.inl hz⟩)
      nlinarith only [show 0 < x+b by omega, mul_nonneg hpos.le (show 0 ≤ z-1 by omega)]
    · subst z
      simp
    · refine iff_of_false (fun h => ?_) (by omega)
      nlinarith only [h,show 0 < x-b by omega, mul_nonneg hpos.le (show 0 ≤ -z-1 by omega)]
  · have h := positive_of_top (a:=-a) (z:=-z) (b:=-b) (x:=x) (by omega) (by simpa using hx)
    exact iff_of_false (by intro h'; linarith only [h,h']) (by omega)

theorem negative {a z b x : ℤ} (hx : z.natAbs + b.natAbs < x) :
    x^2*a + x*z + b < 0 ↔ leading (-a) (-z) (-b) := by
  have h := positive (a:=-a) (z:=-z) (b:=-b) (x:=x) (by simpa using hx)
  rw [← neg_pos, show -(x^2*a + x*z + b) = x^2*(-a) + x*(-z) + (-b) by ring]
  exact h

def filler : ℕ → Program
  | 0 => .zero
  | n+1 => .comp .zero (filler n)

theorem filler_eval (n : ℕ) : (filler n).eval 0 = Part.some 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((filler n).eval 0 >>= Nat.Partrec.Code.zero.eval) = _
    rw [ih, Part.bind_eq_bind, Part.bind_some]; rfl

theorem filler_ge (n : ℕ) : n ≤ Encodable.encode (filler n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (Nat.Partrec.Code.encode_lt_comp .zero _).2)

def pad (n : ℕ) (c : Program) : Program := .comp c (filler n)

theorem pad_pr (n : ℕ) : Primrec (pad n) :=
  Nat.Partrec.Code.primrec₂_comp.comp Primrec.id (Primrec.const _)

theorem pad_nonhalting (n : ℕ) (c : Program) : Nonhalting (pad n c) ↔ Nonhalting c := by
  have h : (pad n c).eval 0 = c.eval 0 := by
    change ((filler n).eval 0 >>= c.eval) = _
    rw [filler_eval, Part.bind_eq_bind, Part.bind_some]
  unfold Nonhalting
  rw [h]

theorem pad_ge (n : ℕ) (c : Program) : n < u (pad n c) := by
  have h : n < Encodable.encode (pad n c) :=
    (filler_ge n).trans_lt (Nat.Partrec.Code.encode_lt_comp c _).2
  exact (h.trans (Nat.lt_succ_self _)).trans (Nat.lt_pow_self (by decide))

abbrev SetOfVars := Finset ℕ

def terms (A B Z : Form) : Finset SetOfVars :=
  ((allTerms A B Z).map List.toFinset).toFinset.erase ∅

def weight (A : Form) (s : SetOfVars) : ℤ :=
  ((A.1.map List.toFinset).count s : ℤ) - (A.2.map List.toFinset).count s

def coefficient (A B Z : Form) (c : Program) (s : SetOfVars) : ℤ :=
  (u c:ℤ)^2 * weight A s + u c * (-3*weight Z s) + weight B s

variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : ℕ → Obs Ω)

theorem count_sum (t : Finset SetOfVars) (p : List SetOfVars)
    (hp : ∀ s ∈ p, s ≠ ∅ → s ∈ t) :
    part μ.H v p = ∑ s ∈ t, ((p.count s):ℝ) * μ.H (s.sup v) := by
  induction p with
  | nil => simp [part]
  | cons a p ih =>
    have h := ih (fun s hs => hp s (.tail _ hs))
    have hc (s : SetOfVars) : ((a::p).count s:ℝ) =
        (if a = s then 1 else 0) + (p.count s:ℝ) := by
      simp [List.count_cons,add_comm]
    simp_rw [hc,add_mul,ite_mul,one_mul,zero_mul]
    rw [sum_add_distrib,← h,sum_ite_eq]
    by_cases e : a = ∅
    · simp [part,e,μ.shannon.empty]
    · simp [part,hp a (.head _) e]

theorem form_sum (t : Finset SetOfVars) (A : Form)
    (hp : ∀ r ∈ A.1, r.toFinset ≠ ∅ → r.toFinset ∈ t)
    (hn : ∀ r ∈ A.2, r.toFinset ≠ ∅ → r.toFinset ∈ t) :
    form A μ v = ∑ s ∈ t, (weight A s:ℝ) * μ.H (s.sup v) := by
  unfold form score linval
  rw [count_sum μ v t _ _, count_sum μ v t _ _,← sum_sub_distrib]
  · simp [weight,sub_mul]
  all_goals
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    first | exact hp r hr | exact hn r hr

theorem collect (A B Z : Form) (c : Program) :
    expression A B Z c μ v =
      ∑ s ∈ terms A B Z, (coefficient A B Z c s:ℝ) * μ.H (s.sup v) := by
  have cover (r : List ℕ) (hr : r ∈ allTerms A B Z) (h : r.toFinset ≠ ∅) :
      r.toFinset ∈ terms A B Z :=
    mem_erase.mpr ⟨h,List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩
  unfold expression
  rw [form_sum μ v (terms A B Z) A, form_sum μ v (terms A B Z) B,
    form_sum μ v (terms A B Z) Z, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  · refine sum_congr rfl (fun s _ => ?_)
    unfold coefficient
    push_cast
    ring
  all_goals
    intro r hr
    exact cover r (by simp [allTerms,hr])

def bound (A B Z : Form) : ℕ :=
  (terms A B Z).sup fun s => (-3*weight Z s).natAbs + (weight B s).natAbs

theorem enough (A B Z : Form) (c : Program) {s : SetOfVars} (hs : s ∈ terms A B Z) :
    ((-3*weight Z s).natAbs:ℤ) + (weight B s).natAbs < u (pad (bound A B Z) c) := by
  have : (-3*weight Z s).natAbs + (weight B s).natAbs < u (pad (bound A B Z) c) :=
    (le_sup (f:=fun t => (-3*weight Z t).natAbs + (weight B t).natAbs) hs).trans_lt
      (pad_ge (bound A B Z) c)
  exact_mod_cast this

open Classical in
theorem stable (A B Z : Form) :
    ∃ P N : Finset SetOfVars, ∀ c,
      (terms A B Z).filter (fun s => 0 < coefficient A B Z (pad (bound A B Z) c) s) = P ∧
      (terms A B Z).filter (fun s => coefficient A B Z (pad (bound A B Z) c) s < 0) = N := by
  refine ⟨(terms A B Z).filter fun s => leading (weight A s) (-3*weight Z s) (weight B s),
    (terms A B Z).filter fun s => leading (-weight A s) (-(-3*weight Z s)) (-weight B s),
    fun c => ⟨?_,?_⟩⟩
  · ext s
    simp only [mem_filter]
    exact and_congr_right fun hs => positive (enough A B Z c hs)
  · ext s
    simp only [mem_filter]
    exact and_congr_right fun hs => negative (enough A B Z c hs)

theorem fixed_instance :
    ∃ A B Z : Form, ∀ c, (Valid A B Z c ↔ Nonhalting c) ∧
      ((c.eval 0).Dom → BadUniform A B Z c) := by
  obtain ⟨Q,X,finQ,finX,M,a,fresh,h⟩ := unary_source
  obtain ⟨A,B,Z,p,m⟩ := Impl.build M a fresh
  have hb (c : Program) (d : (c.eval 0).Dom) := uniform_bad fresh m c ((h c).mpr d)
  refine ⟨A,B,Z,fun c => ⟨⟨?_,?_⟩,hb c⟩⟩
  · intro hvalid hc
    obtain ⟨Y,fin,grp,w,hlt,_⟩ := hb c hc
    exact hlt.not_ge (hvalid _ _)
  · intro hn
    exact window_valid (extend_of_chain p) c (fun d => hn ((h c).mp d))

def CollectedValid (A B Z : Form) (c : Program) : Prop :=
  ∀ {X : Type} [Fintype X] (ν : Law X) (w : ℕ → Obs X),
    0 ≤ ∑ s ∈ terms A B Z, (coefficient A B Z c s:ℝ) * ν.H (s.sup w)

theorem valid_iff (A B Z : Form) (c : Program) : CollectedValid A B Z c ↔ Valid A B Z c := by
  constructor
  · intro h X fin ν w
    rw [collect]
    exact h _ _
  · intro h X fin ν w
    rw [← collect]
    exact h _ _

/-- After aggregating coefficients of the same nonempty entropy sets, the
positive and negative supports are both fixed throughout a co-r.e.-complete
family. The theorem gives no small numerical bound on the negative support. -/
theorem fixed_signs :
    ∃ (A B Z : Form) (f : Program → Program) (P N : Finset SetOfVars),
      Primrec f ∧ Function.Injective f ∧
      CoREComplete (fun c => CollectedValid A B Z (f c)) ∧
      ∀ c, (CollectedValid A B Z (f c) ↔ Nonhalting c) ∧
        ((c.eval 0).Dom → BadUniform A B Z (f c)) ∧
        (terms A B Z).filter (fun s => 0 < coefficient A B Z (f c) s) = P ∧
        (terms A B Z).filter (fun s => coefficient A B Z (f c) s < 0) = N := by
  obtain ⟨A,B,Z,h⟩ := fixed_instance
  obtain ⟨P,N,hs⟩ := stable A B Z
  let f := pad (bound A B Z)
  have he (c : Program) : CollectedValid A B Z (f c) ↔ Nonhalting c :=
    (valid_iff A B Z (f c)).trans ((h (f c)).1.trans (pad_nonhalting _ _))
  refine ⟨A,B,Z,f,P,N,pad_pr _,?_,⟨?_,?_⟩,fun c => ⟨he c,?_,hs c⟩⟩
  · intro c d e
    exact (Nat.Partrec.Code.comp.inj e).1
  · exact ReductionCertificate.hardness
      (P:=fun c => CollectedValid A B Z (f c)) Primrec.id he
  · exact (ComputablePred.halting_problem_re 0).of_eq fun c =>
      not_not.symm.trans (not_congr (he c).symm)
  · intro halt
    apply (h (f c)).2
    by_contra hbad
    exact ((pad_nonhalting _ _).mp hbad) halt

end Amplify.Fixed.Signs
