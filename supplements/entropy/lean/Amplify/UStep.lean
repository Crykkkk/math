import Amplify.UDevice

/-! The operational reading of a table entry on one common trace. -/
noncomputable section
namespace Amplify.U
open Finset Classical
variable {S A I : Type} {T : Table S A I}
    {δ F : ℝ} {empty : S → ℝ} {N : ℕ}

namespace Trace
variable (c : Trace T δ F empty N)
def Has (T : Table S A I) (r : Rule S A) := ∃ i, T.rule i = r

theorem fire {r : Rule S A} (hr : Has T r) (z : ℤ) (st st' : Stacks A)
    (hu : r.Updates st st') (hf : Fits N r.both z st)
    (lo : -(N:ℤ) ≤ r.dest z) (hi : r.dest z ≤ N) :
    (∑ a, c.d r.both z (r.old a) st) ≤
      (∑ j, c.d r.both (r.dest z) (r.new j) st') + (r.span st:ℝ) * (4096*δ) := by
  obtain ⟨i,rfl⟩ := hr
  exact c.step i z st st' hu hf lo hi

variable {z : ℤ} {st : Stacks A} {x y u : S}
theorem rest {k l : ℕ} {p : Fin k → S} {q : Fin l → S} {a : A} {h : k+l ≤ 3}
    (r : Has T (Gate.stationary a (st true).head? p q h)) (hf : Fits N false z st) :
    (∑ i, c.d false z (p i) st) ≤ (∑ j, c.d false z (q j) st) +
      ((st true).length + 1 : ℝ) * (4096*δ) := by
  have hu : (Gate.stationary a (st true).head? p q h).Updates st st := by
    refine ⟨?_,by simp [Gate.stationary],by simp [Gate.stationary],fun _ => rfl⟩
    intro s hs
    have : s = true := hs.resolve_left (by simp [Gate.stationary,Rule.both])
    subst s; rfl
  have e := c.fire r z st st hu hf hf.1 hf.2.1
  simpa only [Gate.stationary,Rule.both,Rule.span,Rule.dest,Rule.moving,Bool.false_and,
    Bool.false_or,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one] using e

theorem plus {a : A}
    (r : ∀ rev, Has T (Gate.plus a (st true).head? x y u rev))
    (hf : Fits N false z st) :
    |c.d false z x st + c.d false z y st - c.d false z u st| ≤
      ((st true).length + 1 : ℝ) * (4096*δ) := by
  have h₁ := c.rest (p:=Gate.two x y) (q:=Gate.one u) (h:=by decide) (a:=a) (r false) hf
  have h₂ := c.rest (p:=Gate.one u) (q:=Gate.two x y) (h:=by decide) (a:=a) (r true) hf
  simp [Gate.two,Gate.one,Fin.sum_univ_two] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h₁, sub_le_iff_le_add'.mpr h₂⟩

theorem same {a : A}
    (r : ∀ rev, Has T (Gate.same a (st true).head? x y rev))
    (hf : Fits N false z st) :
    |c.d false z x st - c.d false z y st| ≤
      ((st true).length + 1 : ℝ) * (4096*δ) := by
  have h₁ := c.rest (p:=Gate.one x) (q:=Gate.one y) (h:=by decide) (a:=a) (r false) hf
  have h₂ := c.rest (p:=Gate.one y) (q:=Gate.one x) (h:=by decide) (a:=a) (r true) hf
  simp [Gate.one] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h₁, sub_le_iff_le_add'.mpr h₂⟩

theorem child {b : A} (go : Has T (Gate.push b (st true).head? x y))
    (back : Has T (Gate.pop b x y)) (h : Fits N false z st)
    (h' : Fits N false (z-1) (Gate.cons b st)) :
    |c.d false z x st - c.d false (z-1) y (Gate.cons b st)| ≤
      ((st true).length + 2 : ℝ) * (4096*δ) := by
  have a : (Gate.push b (st true).head? x y).Updates st (Gate.cons b st) := by
    refine ⟨?_,by simp [Gate.push],fun _ => rfl,by simp [Gate.push,Rule.moving]⟩
    intro s hs
    have : s = true := hs.resolve_left (by simp [Gate.push,Rule.both])
    subst s; rfl
  have e : (Gate.pop b x y).Updates (Gate.cons b st) st := by
    refine ⟨?_,fun _ => rfl,by simp [Gate.pop],by simp [Gate.pop,Rule.moving]⟩
    intro s hs
    have : s = true := hs.resolve_left (by simp [Gate.pop,Rule.both])
    subst s; rfl
  have y₁ : (Gate.push b (st true).head? x y).dest z = z-1 := by
    simp [Gate.push,Rule.dest,Rule.moving,offset,sub_eq_add_neg]
  have y₂ : (Gate.pop b x y).dest (z-1) = z := by
    simp [Gate.pop,Rule.dest,Rule.moving,offset]
  have f := c.fire go z st (Gate.cons b st) a h
    (by rw [y₁]; exact h'.1) (by rw [y₁]; exact h'.2.1)
  have g := c.fire back (z-1) (Gate.cons b st) st e h'
    (by rw [y₂]; exact h.1) (by rw [y₂]; exact h.2.1)
  rw [y₁] at f
  rw [y₂] at g
  simp [Gate.push,Gate.pop,Gate.one,Rule.span,Rule.both,Rule.moving,Gate.cons] at f g
  exact abs_sub_le_iff.mpr ⟨by linarith only [f],by linarith only [g]⟩

end Trace
end Amplify.U
