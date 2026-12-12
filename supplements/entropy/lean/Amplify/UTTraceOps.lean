import Amplify.ULemma2
import Amplify.UTree

/-! Elementary operations on whole traces. A single witness is used for
all configurations in a window, including every stationary instruction. -/
noncomputable section
namespace Amplify.U
open Classical Finset
set_option synthInstance.maxSize 2048
variable {Q A I : Type} {T : Table Q A I}

theorem Fits.empty (N : ℕ) (b : Bool) : Fits (A := A) N b 0 (fun _ => []) := by
  simp [Fits]

theorem Fits.right {N : ℕ} {z : ℤ} {s : Stacks A} (h : Fits N true z s) :
    Fits N false z s := ⟨h.1, h.2.1, fun a _ => h.2.2 a (Or.inl rfl)⟩

/-- A legal transition stays in the window whenever its head does.
In one-stack mode the inactive side has no length restriction. -/
theorem Rule.Updates.fits {r : Rule Q A} {N : ℕ} {z : ℤ} {s t : Stacks A}
    (u : r.Updates s t) (h : Fits N r.both z s) (lo : -(N:ℤ) ≤ r.dest z)
    (hi : r.dest z ≤ N) : Fits N r.both (r.dest z) t := by
  refine ⟨lo, hi, ?_⟩
  intro i active
  have old := h.2.2 i active
  cases m : r.moving with
  | false =>
    have b : r.both = false := by simp [Rule.moving] at m; simp [Rule.both, m.1]
    have it : i = true := active.resolve_left (by simp [b])
    subst i
    simpa only [Rule.dest,m,Bool.false_eq_true, if_false,u.2.2.2 m] using old
  | true =>
    simp only [Rule.dest,m,if_true] at lo hi ⊢
    by_cases eq : i = r.dir
    · subst i
      have pop : r.pop = true := by
        cases p : r.pop
        · have a : r.push = true := by simpa [Rule.moving,p] using m
          simp [Rule.both,p,r.orientPush p a] at active
        · rfl
      rw [u.2.1 pop,List.length_tail]
      cases d : r.dir <;> simp [d,offset] at old lo hi ⊢ <;> omega
    · have ie := Bool.eq_not_of_ne eq
      subst i
      have push : r.push = true := by
        cases p : r.push
        · simp [Rule.both,p,r.orientPop p] at active
        · rfl
      rw [u.2.2.1 push,List.length_cons]
      cases d : r.dir <;> simp [d,offset] at old ⊢ <;> omega

namespace Trace
variable {δ ε F G : ℝ} {x y : Q → ℝ} {N : ℕ}

def zero (T : Table Q A I) (N : ℕ) : Trace T 0 0 (fun _ => 0) N where
  d _ _ _ _ := 0
  bounds _ _ _ _ _ := ⟨le_rfl,le_rfl⟩
  read _ := rfl
  entry _ _ _ _ := by simp
  step _ _ _ _ _ _ _ _ := by simp

def add (p : Trace T δ F x N) (q : Trace T ε G y N) :
    Trace T (δ + ε) (F + G) (fun a => x a + y a) N where
  d b z a s := p.d b z a s + q.d b z a s
  bounds b z a s h := ⟨add_nonneg (p.bounds b z a s h).1 (q.bounds b z a s h).1,
    add_le_add (p.bounds b z a s h).2 (q.bounds b z a s h).2⟩
  read a := by rw [p.read,q.read]
  entry z s e h := by linarith only [p.entry z s e h,q.entry z s e h]
  step i z s t u h l r := by
    rw [sum_add_distrib,sum_add_distrib]
    linarith only [p.step i z s t u h l r,q.step i z s t u h l r]

def scale (p : Trace T δ F x N) {c : ℝ} (hc : 0 ≤ c) :
    Trace T (c * δ) (c * F) (fun a => c * x a) N where
  d b z a s := c * p.d b z a s
  bounds b z a s h := ⟨mul_nonneg hc (p.bounds b z a s h).1,
    mul_le_mul_of_nonneg_left (p.bounds b z a s h).2 hc⟩
  read a := by rw [p.read]
  entry z s e h := by linarith only [mul_le_mul_of_nonneg_left (p.entry z s e h) hc]
  step i z s t u h l r := by
    rw [← mul_sum,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (p.step i z s t u h l r) hc]

end Trace
section Eval
variable {K : Type} [Fintype K] (f : Form K)

theorem eval_on_zero : eval f 0 = 0 := by simp [eval]
theorem eval_on_add (g h : Profile K) :
    eval f (g+h) = eval f g + eval f h := by
  simp [eval,mul_add,sum_add_distrib]
theorem eval_on_smul (c : ℝ) (h : Profile K) :
    eval f (c • h) = c * eval f h := by
  simp [eval,smul_eq_mul,mul_sum,mul_left_comm c]
theorem continuous_eval : Continuous (eval f) := by
  unfold eval
  apply continuous_finset_sum
  exact fun i _ => continuous_const.mul (continuous_apply i)
end Eval

variable [Fintype Q] [Fintype A] [Fintype I]

theorem Sound.hull {S : Set (Profile (Key T))} (ok : ∀ g ∈ S, Sound T g)
    {h} (m : Hull S h) : Sound T h := by
  induction m with
  | zero =>
    simp only [Sound,eval_on_zero]
    exact ⟨le_rfl,le_rfl,fun N => ⟨Trace.zero T N⟩⟩
  | basic m => exact ok _ m
  | add _ _ p q =>
    simp only [Sound,eval_on_add]
    exact ⟨add_nonneg p.1 q.1,add_nonneg p.2.1 q.2.1,fun N =>
      ⟨(p.2.2 N).some.add (q.2.2 N).some⟩⟩
  | scale c hc _ p =>
    simp only [Sound,eval_on_smul]
    exact ⟨mul_nonneg hc p.1,mul_nonneg hc p.2.1,fun N => ⟨(p.2.2 N).some.scale hc⟩⟩
end Amplify.U
