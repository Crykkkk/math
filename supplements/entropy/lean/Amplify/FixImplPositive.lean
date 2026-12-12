import Amplify.FixImplRun

/-! The original template fixes all boundary readings before the
horizon or the Markov extension is chosen. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

open CQ.Code
variable [Fintype Q] [Fintype A] {Ω : Type} [Fintype Ω] {μ : Law Ω}
    {v : Values M (Obs Ω)} {δ : ℝ} {s : ℤ} {n N : ℕ}

def frameBound (μ : Law Ω) (v : Values M (Obs Ω)) :=
  ∑ z : Bool, ∑ c : Column, μ.H (site v z (.x c))

variable (C : Horizon μ v n N) (hs : 0 ≤ s ∧ s ≤ 1)
include hs

theorem seed_eq (a : A) : loadV C a s 0 = stat μ.H v (ztest M) (parity s) := by
  have h := C.H_ev s (by omega) (by omega)
  unfold loadV Board.total stat
  refine sum_congr rfl ?_
  intro c _
  rw [zval]
  simp [Board.evidence,Board.stackEv,marked,Post.cfg,Post.stack,Rect.Stack.evidence,
    Board.stack,board,condH,← Obs.pull_sup,h]

theorem terminal_eq (a : A) : backV C a s 0 = stat μ.H v (ctest M) (parity s) := by
  have h := C.H_ev s (by omega) (by omega)
  unfold backV Board.total stat
  refine sum_congr rfl ?_
  intro c _
  rw [cval]
  simp [Board.evidence,Board.stackEv,marked,Post.cfg,Post.stack,Rect.Stack.evidence,
    Board.stack,board,condH,← Obs.pull_sup,h]

theorem load_cap (a : A) : loadV C a s n ≤ stat μ.H v (dtest M) (parity (s-n)) := by
  have h := C.H_ev (s-n) (by omega) (by omega)
  unfold loadV Board.total stat
  apply sum_le_sum
  intro c _
  rw [dval]
  have hl : (board C).u (s-n) (.state c .load) ≤
      (board C).evidence true (s-n) (marked a .load n) c :=
    le_sup_left.trans le_sup_left
  refine (C.law.shannon.cdecr hl _).trans (le_of_eq ?_)
  simp only [board,Function.comp_apply,condH,← Obs.pull_sup,h]

theorem frame_cap (a : A) : execV C a s N ≤ frameBound μ v := by
  let z := place M a n s N
  have hz : z ∈ window (n+1+N) := (run_located (M:=M) (a:=a) (n:=n) hs N).head
  obtain ⟨hl,hr⟩ := mem_Icc.mp hz
  have h := C.H_ev z (by omega) (by omega)
  unfold frameBound
  refine le_trans ?_ (single_le_sum
    (f:=fun b => ∑ c : Column, μ.H (site v b (.x c)))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => μ.shannon.nn _)) (mem_univ (parity z)))
  unfold execV Board.total
  apply sum_le_sum
  intro c _
  exact (C.law.shannon.cond_le _ _).trans (h _).le

def run (ok : Laws (bound μ.H δ) a v) (live : Live M a n N) :
    Rect.Run M a C δ n N (stat μ.H v (ztest M) (parity s)) (stat μ.H v (ctest M) (parity s))
      (stat μ.H v (dtest M) (parity (s-n))) (frameBound μ v) where
  L := loadV C a s
  J := entryV C a s
  R := backV C a s
  X := execV C a s
  seed := seed_eq C hs a
  terminal := terminal_eq C hs a
  cap := load_cap C hs a
  start := rfl
  frame := frame_cap C hs a
  load := loading C ok hs
  pop := readback C ok hs false
  entry := readback C ok hs true
  exec := executing C ok hs live

omit hs

structure Output (M : Machine Q A) (a : A) (P B Z : Curve.Form) : Prop where
  read : ∀ {X : Type} [Fintype X] (μ : Law X) (w : ℕ → Obs X),
    ∃ (v : Values M (Obs X)) (δ : ℝ), Laws (bound μ.H δ) a v ∧
      Curve.form P μ w = stat μ.H v (ctest M) false + stat μ.H v (ctest M) true + 6*(4096*δ) ∧
      Curve.form B μ w = 3*(stat μ.H v (dtest M) false + stat μ.H v (dtest M) true) ∧
      Curve.form Z μ w = stat μ.H v (ztest M) false + stat μ.H v (ztest M) true
  write : ∀ {X : Type} [Fintype X] [AddCommGroup X] (v : Values M (Obs X)),
    (∀ i, Model.Stable (v i)) → Laws (bound (Law.uniform X).H 0) a v →
    ∃ w : ℕ → Obs X, (∀ i, Model.Stable (w i)) ∧
      Curve.form P (Law.uniform X) w = stat (Law.uniform X).H v (ctest M) false +
        stat (Law.uniform X).H v (ctest M) true ∧
      Curve.form B (Law.uniform X) w = 3*(stat (Law.uniform X).H v (dtest M) false +
        stat (Law.uniform X).H v (dtest M) true) ∧
      Curve.form Z (Law.uniform X) w = stat (Law.uniform X).H v (ztest M) false +
        stat (Law.uniform X).H v (ztest M) true

theorem make_output (M : Machine Q A) (a : A) : ∃ P B Z, Output M a P B Z := by
  obtain ⟨P,B,Z,read,write⟩ := Impl.compile (needed M a) (ztest M) (ctest M) (dtest M)
  refine ⟨P,B,Z,?_,?_⟩
  · intro X f μ w
    obtain ⟨v,δ,h,p,b,z⟩ := read μ w
    exact ⟨v,δ,(needs_iff _ _ _).mp h,p,b,z⟩
  · intro X f g v hv h
    exact write v hv ((needs_iff _ _ _).mpr h)

theorem swap_stat (b : Bool → ℝ) (n : ℕ) :
    b (parity (0-n)) + b (parity (1-n)) = b false + b true := by
  have he : parity (1-n) = !(parity (0-n)) := by
    rw [show (1:ℤ)-n = 0-n+offset true by unfold offset; simp; omega,parity_offset]
  rw [he]
  cases parity (0-n) <;> simp [add_comm]

theorem Output.positive {P B Z : Curve.Form} (out : Output M a P B Z) :
    OnChains M a P B Z := by
  intro X f μ w n hn
  obtain ⟨v,δ,ok,hp,hb,hz⟩ := out.read μ w
  let z := stat μ.H v (ztest M)
  let c := stat μ.H v (ctest M)
  let d := stat μ.H v (dtest M)
  refine ⟨packets v,δ,z false,z true,c false,c true,d (parity (0-n)),d (parity (1-n)),
    frameBound μ v,ok.indep,?_,?_,hp,?_,hz,?_⟩
  · exact sum_nonneg (fun _ _ => test_nn _ _ _)
  · exact sum_nonneg (fun _ _ => test_nn _ _ _)
  · rw [swap_stat]
    exact hb
  · intro N live C
    exact ⟨⟨run C (s:=0) (by omega) ok live⟩,⟨run C (s:=1) (by omega) ok live⟩⟩

end Amplify.Fixed.Impl
