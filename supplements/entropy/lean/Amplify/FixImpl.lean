import Amplify.FixImplRead
import Amplify.FixImplRoots
import Amplify.FixedPorts

/-! Unconditional fixed-variable hardness and fixed-schema hardness.
The same three finite integer forms witness both assertions. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

open CQ.Code

theorem stops_of_boundary {n : ℕ} (hn : 0 < n) (f : Flow M a)
    (z : f.L 0 = 4^n) (c : f.R 0 = 1) (b : 3*f.D + 4^n = 16^n) : StopsOn M a n := by
  by_contra run
  have eq : 3*(f.D:ℝ) + 4^n = (4^n:ℝ)^2 := by
    rw [show ((4:ℝ)^n)^2 = (16:ℝ)^n by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    exact_mod_cast b
  have h := f.sound hn run
  simp only [Flow.passes,z,c,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_one] at h
  linarith only [h,eq,show (0:ℝ) < 4^n by positivity,show (0:ℝ) < (4^n:ℝ)^2 by positivity]

variable [Fintype Q] [Fintype A]

theorem Output.negative {P B Z : Curve.Form} (out : Output M a P B Z) (fresh : Fresh M) :
    Realizes M a P B Z := by
  intro n hn f z c b
  obtain ⟨R⟩ := has_routes fresh hn (stops_of_boundary hn f z c b)
  obtain ⟨v,stable,hp,hb,hz⟩ := out.write R.values R.stable R.laws
  exact ⟨R.coords,inferInstance,R.instSpace,v,stable,hp.trans (R.finish_read hn),
    hb.trans R.load_read,hz.trans (R.start_read hn)⟩

theorem build (M : Machine Q A) (a : A) (fresh : Fresh M) :
    ∃ P B Z : Curve.Form, OnChains M a P B Z ∧ Realizes M a P B Z := by
  obtain ⟨P,B,Z,out⟩ := make_output M a
  exact ⟨P,B,Z,out.positive,out.negative fresh⟩

end Amplify.Fixed.Impl

namespace Amplify.Fixed
open CQ.Code

/-- A single fixed support and a single schema work for the whole
reduction. The only program-dependent parameter in the forms is u. -/
theorem fixed_complete :
    ∃ P B Z : Curve.Form, CoREComplete (Curve.Valid P B Z) ∧
    ∃ g : Curve.Program → Instance, Primrec g ∧ ∀ c,
      (schema (Curve.header P B Z)).Fits (g c) ∧ Restricted (g c) ∧
      (BagLe (g c) ↔ Nonhalting c) ∧ (SetLe (g c) ↔ Nonhalting c) :=
  of_implementation Impl.build

end Amplify.Fixed
