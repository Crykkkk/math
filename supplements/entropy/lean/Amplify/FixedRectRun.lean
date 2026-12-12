import Amplify.FixedRectConcrete
import Amplify.FixedFlow

/-! Assemble a finite path from the individual stack tests in one Markov
extension. Length budgets are computed from the direction of each real
instruction and the two stacks of the machine path. -/
noncomputable section
namespace Amplify.Fixed.Rect
variable {Q A : Type} (M : Machine Q A) (a : A)

theorem path_length (n t : ℕ) (i : Bool) :
    ((path M a n t).stack i).length + ((path M a n t).stack (!i)).length ≤ n+t := by
  induction t with
  | zero => cases i <;> simp [path,input,Post.cfg,Post.stack]
  | succ t ih =>
    cases h : M.action (path M a n t).guard with
    | none =>
      rw [path,nextCfg,h]
      exact ih.trans (Nat.le_succ _)
    | some b =>
      rw [path_step M a h]
      cases i <;> cases s : b.s <;> simp [Config.move,s] at * <;> omega

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {U : Bool → Obs Ω}
  {lo hi : ℤ} (C : Chain μ U lo hi) {δ z c d F : ℝ} {k l n N : ℕ}

/-- A single transition read from an actual finite tape. No inequality
on the input and output potentials is assumed beyond their identification
with the corresponding readings (or monotonicity under forgetting). -/
def OnTape (δ : ℝ) (k l : ℕ) (x : ℝ) (y : Fin l → ℝ)
    (shape : Tape (Obs C.Γ) k l → Prop) : Prop :=
  ∃ r : Tape (Obs C.Γ) k l, shape r ∧ r.Tests C.law.H δ ∧ lo ≤ r.left ∧ r.right ≤ hi ∧
    r.packet = C.site ∧ x ≤ r.move.before C.law.H ∧ ∀ j, r.move.after C.law.H j ≤ y j

def LoadShape {V : Type} (t : ℕ) (r : Tape V 4 2) : Prop :=
  r.dir = false ∧ r.both = true ∧ r.p = 0 ∧ r.q = t

def PopShape {V : Type} (t : ℕ) (r : Tape V 1 16) : Prop :=
  r.dir = true ∧ r.both = false ∧ r.p = t+1

def ExecShape {V : Type} (n t : ℕ) (r : Tape V 2 1) : Prop :=
  ∃ b, M.action (path M a n t).guard = some b ∧ r.dir = b.s ∧ r.both = true ∧
    r.p = ((path M a n t).stack r.dir).length ∧
    r.q = ((path M a n t).stack (!r.dir)).length

theorem load_size {V : Type} {t : ℕ} {r : Tape V 4 2} (h : LoadShape t r) :
    r.span ≤ t+2 := by
  unfold Tape.span
  rw [h.2.2.1,h.2.2.2]
  omega

theorem pop_size {V : Type} {t : ℕ} {r : Tape V 1 16} (h : PopShape t r) :
    r.span ≤ t+2 := by
  unfold Tape.span
  rw [h.2.2,r.oneSided h.2.1]
  omega

theorem exec_size {V : Type} {t : ℕ} {r : Tape V 2 1} (h : ExecShape M a n t r) :
    r.span ≤ n+t+2 := by
  obtain ⟨_,_,_,_,hp,hq⟩ := h
  unfold Tape.span
  rw [hp,hq]
  have hh := path_length M a n t r.dir
  omega

structure Run (δ : ℝ) (n N : ℕ) (z c d F : ℝ) where
  L : ℕ → ℝ
  J : ℕ → ℝ
  R : ℕ → ℝ
  X : ℕ → ℝ
  seed : L 0 = z
  terminal : R 0 = c
  cap : L n ≤ d
  start : X 0 = J n
  frame : X N ≤ F
  load : ∀ t < n, OnTape C δ 4 2 (L t) (two (L (t+1)) (J (t+1))) (LoadShape t)
  pop : ∀ t, t+1 < n → OnTape C δ 1 16 (R (t+1)) (fun _ => R t) (PopShape t)
  entry : ∀ t, t+1 < n → OnTape C δ 1 16 (J (t+1)) (fun _ => R t) (PopShape t)
  exec : ∀ t < N, OnTape C δ 2 1 (X t) (fun _ => X (t+1)) (ExecShape M a n t)

variable {M a C}
theorem OnTape.transition {m : ℕ} {x : ℝ} {y : Fin l → ℝ}
    {shape : Tape (Obs C.Γ) k l → Prop}
    (r : OnTape C δ k l x y shape) (small : mi μ.H (U false) (U true) ≤ δ)
    (size : ∀ t, shape t → t.span ≤ m) : Transition C.law.H δ k l m x y := by
  obtain ⟨t,hs,ht,hl,hh,hp,hx,hy⟩ := r
  exact Tape.markov_transition C ht small (size t hs) hl hh hp hx hy

def Run.toPath (r : Run M a C δ n N z c d F)
    (small : mi μ.H (U false) (U true) ≤ δ) : Path C.law.H δ n N z c d F where
  L := r.L
  J := r.J
  R := r.R
  X := r.X
  seed := r.seed
  terminal := r.terminal
  cap := r.cap
  start := r.start
  frame := r.frame
  load t ht := (r.load t ht).transition small (fun _ h => load_size h)
  pop t ht := (r.pop t ht).transition small (fun _ h => pop_size h)
  entry t ht := (r.entry t ht).transition small (fun _ h => pop_size h)
  exec t ht := (r.exec t ht).transition small (fun _ h => exec_size M a h)

def Run.window (r : Run M a C δ n N z c d F)
    (small : mi μ.H (U false) (U true) ≤ δ) : Window n N z c d F (4096*δ) :=
  (r.toPath small).window C.law.shannon ((μ.shannon.mi_nonneg _ _).trans small)

theorem Run.rectangles (r : Run M a C δ n N z c d F)
    (small : mi μ.H (U false) (U true) ≤ δ) :
    ∃ (V : Type) (_ : SemilatticeSup V) (_ : OrderBot V) (H : V → ℝ),
      Shannon H ∧ Nonempty (Path H δ n N z c d F) :=
  ⟨Obs C.Γ,inferInstance,inferInstance,C.law.H,C.law.shannon,⟨r.toPath small⟩⟩

end Amplify.Fixed.Rect
