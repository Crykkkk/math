import Amplify.UTClosed

/-! One bounded potential for the entire infinite tape. This is a statement
about real coordinates, and does not posit an infinite extension of any
particular random variables or subspaces. -/
noncomputable section
namespace Amplify.U
open Classical Finset
set_option synthInstance.maxSize 2048
variable {Q A I : Type} {T : Table Q A I}
    {δ F : ℝ} {x : Q → ℝ} {N M : ℕ}

theorem Fits.mono {b z} {s : Stacks A} (h : Fits N b z s) (m : N ≤ M) :
    Fits M b z s := by
  have a := h.1
  have c := h.2.1
  refine ⟨by omega,by omega,?_⟩
  intro i e
  obtain ⟨l,r⟩ := h.2.2 i e
  constructor <;> omega

theorem Fits.some (b : Bool) (z : ℤ) (s : Stacks A) : ∃ N, Fits N b z s := by
  refine ⟨z.natAbs + (s true).length + (s false).length,by omega,by omega,?_⟩
  intro i _
  cases i <;> simp only [offset, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, Int.natCast_add] <;> omega

theorem Trace.Checks.mono {d : Trace.Vector Q A} (h : Trace.Checks T δ F x M d)
    (m : N ≤ M) : Trace.Checks T δ F x N d := by
  refine ⟨fun b z a s e => h.1 b z a s (e.mono m),h.2.1,
    fun z s l e => h.2.2.1 z s l (e.mono m),?_⟩
  intro i z s t u e l r
  exact h.2.2.2 i z s t u (e.mono m) (by omega) (by omega)

theorem Trace.simultaneous (hf : 0 ≤ F) (w : ∀ N, Nonempty (Trace T δ F x N)) :
    ∃ d, ∀ N, Trace.Checks T δ F x N d := by
  let P := fun N => {v : Unit × Cube Q A | Checks T δ F x N (unpack F v.2)}
  have hp : ∀ N, IsClosed (P N) := fun N => isClosed_checks T N continuous_const
    continuous_const (fun _ => continuous_const) (continuous_unpack continuous_const)
  have hn : ∀ N, (P N).Nonempty := fun N => ⟨((),pack (w N).some hf),packed_checks (w N).some hf⟩
  have hd : ∀ N, P (N+1) ⊆ P N := fun N _ h => Checks.mono h (Nat.le_succ N)
  obtain ⟨p,m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    P hd hn (hp 0).isCompact hp
  exact ⟨unpack F p.2,Set.mem_iInter.mp m⟩

structure GlobalTrace (T : Table Q A I) (δ F : ℝ) (x : Q → ℝ) where
  d : Trace.Vector Q A
  bounds : ∀ b z a s, 0 ≤ d b z a s ∧ d b z a s ≤ F
  read : ∀ a, d false 0 a (fun _ => []) = x a
  entry : ∀ z s, s false = [] → d false z T.entry s ≤ d true z T.entry s + 3*δ
  step : ∀ (i : I) z s t, let r := T.rule i
    r.Updates s t → (∑ a, d r.both z (r.old a) s) ≤
      (∑ j, d r.both (r.dest z) (r.new j) t) + (r.span s:ℝ) * (4096*δ)

theorem Trace.global_of_windows (hf : 0 ≤ F) (w : ∀ N, Nonempty (Trace T δ F x N)) :
    Nonempty (GlobalTrace T δ F x) := by
  obtain ⟨d,p⟩ := Trace.simultaneous hf w
  refine ⟨⟨d,?_,(p 0).2.1,?_,?_⟩⟩
  · intro b z a s
    obtain ⟨n,h⟩ := Fits.some b z s
    exact (p n).1 b z a s h
  · intro z s e
    obtain ⟨n,h⟩ := Fits.some true z s
    exact (p n).2.2.1 z s e h
  · intro i z s t
    dsimp only
    intro u
    obtain ⟨n,h⟩ := Fits.some (T.rule i).both z s
    let m := n + ((T.rule i).dest z).natAbs
    exact (p m).2.2.2 i z s t u (h.mono (Nat.le_add_right _ _))
      (by unfold m; omega) (by unfold m; omega)

def GlobalTrace.window (p : GlobalTrace T δ F x) (N : ℕ) : Trace T δ F x N where
  d := p.d
  bounds b z a s _ := p.bounds b z a s
  read := p.read
  entry z s e _ := p.entry z s e
  step i z s t u _ _ _ := p.step i z s t u

theorem Sound.globalTrace [Fintype Q] [Fintype A] [Fintype I]
    {h : Profile (Key T)} (m : Sound T h) :
    Nonempty (GlobalTrace T (eval (defect T) h) (eval (frameRow T) h)
      (fun q => eval (readRow T q) h)) :=
  Trace.global_of_windows m.2.1 m.2.2

end Amplify.U
