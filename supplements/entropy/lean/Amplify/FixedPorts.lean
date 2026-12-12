import Amplify.FixedFlow

/-! Actual port assignments for the finite halting construction. In the
execution part the same rule may be used many times. Injectivity is
required across all old roots of a guard, not just within one level. -/
noncomputable section
namespace Amplify.Fixed
open Classical Finset
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

theorem tail_ext {l r : List A} (h : l.head? = r.head?) (t : l.tail = r.tail) : l = r := by
  cases l <;> cases r <;> simp_all

theorem move_inj {x y : Config Q A} {b : Act Q A}
    (g : x.guard = y.guard) (h : x.move b = y.move b) : x = y := by
  rcases x with ⟨p,l⟩
  rcases y with ⟨q,r⟩
  have eq : p = q := congrArg Prod.fst g
  subst q
  have hs := congrArg Config.stack h
  have e : l = r := by
    funext i
    have t := congrFun hs i
    by_cases hi : i = b.s
    · apply tail_ext (congrFun (congrArg Prod.snd g) i)
      simpa [Config.move,hi] using t
    · simpa [Config.move,hi] using t
  rw [e]

namespace Flow
variable (f : Flow M a)

/-- Rows of a source fiber and all the slots allocated to it. -/
def loadMap (t : ℕ) : Fin 4 × Fin (f.L t) ↪
    Fin (f.L (t+1)) ⊕ Fin (f.W (input M a (t+1))) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using f.load t))

def backMap (t : ℕ) : Fin (f.R (t+1)) ↪ Fin 16 × Fin (f.R t) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using f.pop t))

def entryMap (t : ℕ) : Fin (f.W (input M a (t+1))) ↪ Fin 16 × Fin (f.R t) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using f.entry t))

def execMap (x : Config Q A) (b : Act Q A) (h : M.action x.guard = some b) :
    Fin 2 × Fin (f.W x) ↪ Fin (f.W (x.move b)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using f.exec x b h))

abbrev Roots := (x : Config Q A) × Fin (f.W x)
abbrev Sources (r : Guard Q A) :=
  (x : {x : Config Q A // x.guard = r}) × Fin 2 × Fin (f.W x.val)

theorem finite_roots : Finite f.Roots := by
  letI : Fintype {x : Config Q A // f.W x ≠ 0} := f.finiteW.fintype
  let g : f.Roots → (x : {x : Config Q A // f.W x ≠ 0}) × Fin (f.W x.val) :=
    fun y => ⟨⟨y.1,Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) y.2.isLt)⟩,y.2⟩
  let j : ((x : {x : Config Q A // f.W x ≠ 0}) × Fin (f.W x.val)) → f.Roots :=
    fun y => ⟨y.1.val,y.2⟩
  exact Finite.of_injective g (Function.LeftInverse.injective (g:=j) (by intro x; rfl))

def route {r : Guard Q A} {b : Act Q A} (h : M.action r = some b) :
    f.Sources r ↪ f.Roots where
  toFun p := ⟨p.1.val.move b, f.execMap p.1.val b ((congrArg M.action p.1.property).trans h) p.2⟩
  inj' := by
    rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ e
    have m : x.move b = y.move b := congrArg Sigma.fst e
    have eq := move_inj (hx.trans hy.symm) m
    subst y
    have e' : f.execMap x b ((congrArg M.action hx).trans h) i = f.execMap x b ((congrArg M.action hx).trans h) j :=
      eq_of_heq (Sigma.mk.inj e).2
    exact congrArg _ ((f.execMap x b ((congrArg M.action hx).trans h)).injective e')

theorem cap : ∃ B : ℕ, ∀ x, f.W x ≤ B := by
  obtain ⟨B,hB⟩ := (f.finiteW.image f.W).bddAbove
  refine ⟨B,fun x => ?_⟩
  by_cases h : f.W x = 0
  · exact h ▸ Nat.zero_le _
  · exact hB ⟨x,h,rfl⟩

theorem load_cap (t : ℕ) : f.L t ≤ f.D :=
  (Finset.single_le_sum (f:=f.L) (fun _ _ => Nat.zero_le _) (mem_range.mpr
    (Nat.lt_succ_self t))).trans (f.cost (t+1))

def window (n N B : ℕ) (h : ¬ StopsOn M a n) (hb : ∀ x, f.W x ≤ B) :
    Window n N (f.L 0) (f.R 0) f.D B 0 where
  L t := f.L t
  R t := f.R t
  J t := f.W (input M a t)
  X t := f.W (path M a n t)
  seed := rfl
  terminal := rfl
  cap := Nat.cast_le.mpr (f.load_cap _)
  load t _ := by simp only [mul_zero,add_zero]; exact_mod_cast f.load t
  pop t _ := by simp only [mul_zero,add_zero]; exact_mod_cast f.pop t
  entry t _ := by simp only [mul_zero,add_zero]; exact_mod_cast f.entry t
  start := rfl
  exec t _ := by
    simp only [mul_zero,add_zero]
    cases e : M.action (path M a n t).guard with
    | none => exact (h ((stops_iff M a n).mpr ⟨t,e⟩)).elim
    | some b =>
      rw [path_step M a e]
      exact_mod_cast f.exec _ _ e
  frame := Nat.cast_le.mpr (hb _)

def passes (n : ℕ) : Prop :=
  3 * (4:ℝ)^n * f.L 0 ≤ ((4:ℝ)^n)^2 * f.R 0 + 3*(f.D:ℝ)

theorem sound (hn : 0 < n) (h : ¬ StopsOn M a n) : f.passes n := by
  obtain ⟨B,hb⟩ := f.cap
  have p := select_bound hn (le_refl (0:ℝ)) (Nat.cast_nonneg (α:=ℝ) (f.R 0))
    (fun N => ⟨f.window n N B h hb⟩)
  simpa [passes,add_comm] using p

end Flow

theorem flow_iff (fresh : Fresh M) (hn : 0 < n) :
    (∀ f : Flow M a, f.passes n) ↔ ¬ StopsOn M a n := by
  refine ⟨fun hall d => ?_,fun h f => f.sound hn h⟩
  obtain ⟨f,z,c,b⟩ := make_flow fresh hn d
  have eq : 3*(f.D:ℝ) + 4^n = (4^n:ℝ)^2 := by
    rw [show ((4:ℝ)^n)^2 = (16:ℝ)^n by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    exact_mod_cast b
  have h := hall f
  simp only [Flow.passes,z,c,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_one] at h
  linarith only [h,eq,show (0:ℝ) < 4^n by positivity,show (0:ℝ) < (4^n:ℝ)^2 by positivity]

/-- Universal comparison for finite integral multiplicities of one machine.
This is an intermediate problem. It has no entropy assumptions. -/
theorem flow_complete :
    ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (M : Machine Q A) (a : A),
    Fresh M ∧ CoREComplete (fun c : Nat.Partrec.Code =>
      ∀ f : Flow M a, f.passes (Encodable.encode c + 1)) := by
  obtain ⟨Q,A,fq,fa,M,a,fresh,h⟩ := unary_source
  have e (c : Nat.Partrec.Code) :
      (∀ f : Flow M a, f.passes (Encodable.encode c + 1)) ↔ Nonhalting c :=
    (flow_iff fresh (Nat.succ_pos _)).trans (not_congr (h c))
  refine ⟨Q,A,fq,fa,M,a,fresh,?_,?_⟩
  · exact ReductionCertificate.hardness (P:=fun c : Nat.Partrec.Code => ∀ f : Flow M a, f.passes (Encodable.encode c + 1)) Primrec.id e
  · exact (ComputablePred.halting_problem_re 0).of_eq fun c =>
      (not_not.symm.trans (not_congr (e c).symm))

end Amplify.Fixed
