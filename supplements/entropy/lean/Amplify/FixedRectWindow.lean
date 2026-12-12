import Amplify.FixedRect
import Amplify.FixedScale

/-! From local rectangles to the four groups of finite-window inequalities.
Source domination permits the right-only read-back rule to forget the old
left stack. Only the boundary parameters are shared across all horizons. -/
noncomputable section
namespace Amplify.Fixed.Rect
open Finset

variable {V : Type} [SemilatticeSup V] [OrderBot V] {H : V → ℝ}
    {δ Z C D F Z' C' D' F' : ℝ} {n N k l m : ℕ}

/-- Each slot is compared with its own destination potential. -/
def Transition (H : V → ℝ) (δ : ℝ) (k l m : ℕ) (x : ℝ) (y : Fin l → ℝ) : Prop :=
  ∃ r : Move V k l, r.Local H δ m ∧ x ≤ r.before H ∧ ∀ j, r.after H j ≤ y j

theorem Transition.bound {x : ℝ} {y : Fin l → ℝ} (t : Transition H δ k l m x y)
    (sh : Shannon H) (nn : 0 ≤ δ) (hk : k ≤ 4) (hl : l ≤ 16) :
    (k:ℝ) * x ≤ ∑ j, y j + (m:ℝ) * (4096 * δ) := by
  obtain ⟨r,a,hx,hy⟩ := t
  exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    ((a.R1 sh nn hk hl).trans (add_le_add (sum_le_sum fun j _ => hy j) le_rfl))

/-- A split into slots L and J, with a common set of old sources. -/
def two (x y : ℝ) (i : Fin 2) : ℝ := if i = 0 then x else y

theorem Transition.load {x a b : ℝ} (t : Transition H δ 4 2 m x (two a b))
    (sh : Shannon H) (nn : 0 ≤ δ) :
    4 * x ≤ a + b + (m:ℝ) * (4096 * δ) := by
  simpa [Fin.sum_univ_two,two] using t.bound sh nn (by decide) (by decide)

theorem Transition.pop {x y : ℝ} (t : Transition H δ 1 16 m x (fun _ => y))
    (sh : Shannon H) (nn : 0 ≤ δ) :
    x ≤ 16 * y + (m:ℝ) * (4096 * δ) := by
  simpa [nsmul_eq_mul] using t.bound sh nn (by decide) (by decide)

theorem Transition.exec {x y : ℝ} (t : Transition H δ 2 1 m x (fun _ => y))
    (sh : Shannon H) (nn : 0 ≤ δ) :
    2 * x ≤ y + (m:ℝ) * (4096 * δ) := by
  simpa using t.bound sh nn (by decide) (by decide)

/-- Evidence comparison used by the one-sided entry rule: forgetting
any part of a frame's evidence can only increase the potential. -/
theorem forget (sh : Shannon H) (x full partialEv : Column → V)
    (h : ∀ c, partialEv c ≤ full c) :
    ∑ c, condH H (x c) (full c) ≤ ∑ c, condH H (x c) (partialEv c) :=
  sum_le_sum fun c _ => sh.cdecr (h c) _

/-- Every transition on the path lives in the same Shannon extension for
this window. Longer windows may have unrelated extension spaces. -/
structure Path (H : V → ℝ) (δ : ℝ) (n N : ℕ) (Z C D F : ℝ) where
  L : ℕ → ℝ
  J : ℕ → ℝ
  R : ℕ → ℝ
  X : ℕ → ℝ
  seed : L 0 = Z
  terminal : R 0 = C
  cap : L n ≤ D
  load : ∀ t < n, Transition H δ 4 2 (t+2) (L t) (two (L (t+1)) (J (t+1)))
  pop : ∀ t, t+1 < n → Transition H δ 1 16 (t+2) (R (t+1)) (fun _ => R t)
  entry : ∀ t, t+1 < n → Transition H δ 1 16 (t+2) (J (t+1)) (fun _ => R t)
  start : X 0 = J n
  exec : ∀ t < N, Transition H δ 2 1 (n+t+2) (X t) (fun _ => X (t+1))
  frame : X N ≤ F

def Path.window (p : Path H δ n N Z C D F) (sh : Shannon H) (nn : 0 ≤ δ) :
    Window n N Z C D F (4096 * δ) where
  L := p.L
  J := p.J
  R := p.R
  X := p.X
  seed := p.seed
  terminal := p.terminal
  cap := p.cap
  start := p.start
  frame := p.frame
  load t ht := by simpa using (p.load t ht).load sh nn
  pop t ht := by simpa using (p.pop t ht).pop sh nn
  entry t ht := by simpa using (p.entry t ht).pop sh nn
  exec t ht := by simpa using (p.exec t ht).exec sh nn

def Paths (δ : ℝ) (n : ℕ) (Z C D F : ℝ) : Prop :=
  ∀ N, ∃ (V : Type) (_ : SemilatticeSup V) (_ : OrderBot V) (H : V → ℝ),
    Shannon H ∧ Nonempty (Path H δ n N Z C D F)

theorem Paths.windows (p : Paths δ n Z C D F) (nn : 0 ≤ δ) (N : ℕ) :
    Nonempty (Window n N Z C D F (4096 * δ)) := by
  obtain ⟨V,s,b,H,sh,⟨a⟩⟩ := p N
  exact ⟨a.window sh nn⟩

theorem parities (hn : 0 < n) (nn : 0 ≤ δ) (hc : 0 ≤ C) (hc' : 0 ≤ C')
    (p : Paths δ n Z C D F) (p' : Paths δ n Z' C' D' F') :
    3 * 4^n * (Z+Z') ≤ (4^n)^2 * (C+C'+6*(4096*δ)) + 3*(D+D') :=
  both_parities hn (mul_nonneg (by norm_num) nn) hc hc' (p.windows nn) (p'.windows nn)

end Amplify.Fixed.Rect
