import Amplify.RankChain

/-! Unfold an arrangement along the rank chain. -/
noncomputable section
namespace Amplify.Rank
open Classical
variable {Q A Ω Γ ι K : Type} [Fintype Q] [Fintype A] [Field K] [AddCommGroup Ω]
  [Module K Ω] [AddCommGroup Γ] [Module K Γ]
variable {M : Machine Q A} {ε : ℝ}
namespace Unfold

def pull (f : Ω →ₗ[K] Γ) (u : ι → Submodule K Ω) : ι → Submodule K Γ := fun k => Rank.pull f (u k)


theorem pull_packet (f : Ω →ₗ[K] Γ) (u : Site Q A (Submodule K Ω)) :
    packet (pull f u) = Rank.pull f (packet u) := by
  unfold packet
  generalize (Finset.univ : Finset (SiteKey Q A)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Rank.pull_sup, ih]
    rfl

variable {u w : Site Q A (Submodule K Ω)} {e g : Edge Q A (Submodule K Ω)}
variable {f : Ω →ₗ[K] Γ} {i : Bool} {r : Guard Q A} {a : Act Q A} {c : Col}

theorem transfer_site (hf : Function.Injective f) (d : SiteOK H ε u) :
    SiteOK H ε (pull f u) := by
  constructor
  · simpa only [frameTC, frames, pull, ← Rank.pull_sup, preserve hf] using d.tc
  · rw [pull_packet]
    simpa only [condH, frames, pull, ← Rank.pull_sup, preserve hf] using d.all
  · intro j q
    simpa only [condH, pull, ← Rank.pull_sup, preserve hf] using d.state j q
  · intro j i a
    simpa only [condH, pull, ← Rank.pull_sup, preserve hf] using d.digit j i a
  · intro j i
    simpa only [condH, pull, ← Rank.pull_sup, preserve hf] using d.aux j i

section
omit [Fintype Q] [Fintype A]

theorem transfer_bridge (hf : Function.Injective f) (d : BridgeOK H ε u w e i) :
    BridgeOK H ε (pull f u) (pull f w) (pull f e) i := by
  constructor
  · intro j
    simpa only [condH, pull, ← Rank.pull_sup, preserve hf] using d.d j
  · intro j
    simpa only [condH, pull, ← Rank.pull_sup, preserve hf] using d.l j

theorem transfer_root (hf : Function.Injective f) (d : RootOK H ε u w e g r a c) :
    RootOK H ε (pull f u) (pull f w) (pull f e) (pull f g) r a c := by
  constructor
  · simpa only [mi, src, pairAt, pull, ← Rank.pull_sup, preserve hf] using d.jointMI
  · simpa only [condH, frames, pull, ← Rank.pull_sup, preserve hf] using d.jointFD
  · simpa only [condH, src, guardPair, pairAt, test, pull, ← Rank.pull_sup, preserve hf] using d.decode
  · simpa only [condH, guardPair, pairAt, test, pull, ← Rank.pull_sup, preserve hf] using d.state
  · simpa only [condH, guardPair, pairAt, test, pull, ← Rank.pull_sup, preserve hf] using d.newTop
  · simpa only [condH, guardPair, pairAt, test, pull, ← Rank.pull_sup, preserve hf] using d.oldTop
  · simpa only [condH, pull, ← Rank.pull_sup, preserve hf] using d.firstD
  · intro he
    simpa only [condH, guardPair, pairAt, test, pull, ← Rank.pull_sup, preserve hf] using d.emptyPop he
  · intro he
    simpa only [condH, guardPair, pairAt, pairD, test, pull, ← Rank.pull_sup, preserve hf] using
      d.nonemptyPop he

theorem transfer_push (hf : Function.Injective f) (d : PushOK H ε u w e r a c) :
    PushOK H ε (pull f u) (pull f w) (pull f e) r a c := by
  simpa only [PushOK, condH, guardPair, pairAt, pairD, test, pull, ← Rank.pull_sup, preserve hf] using d

theorem transfer_tail (hf : Function.Injective f) (d : TailOK H ε u w e r c i) :
    TailOK H ε (pull f u) (pull f w) (pull f e) r c i := by
  constructor
  · simpa only [mi, src, pairAt, pull, ← Rank.pull_sup, preserve hf] using d.maskMI
  · simpa only [condH, frames, pull, ← Rank.pull_sup, preserve hf] using d.maskFD
  · intro b
    simpa only [condH, pairL, pairR, pairAt, pull, ← Rank.pull_sup, preserve hf] using d.digit b
  · simpa only [condH, pairL, pairD, pairAt, pull, ← Rank.pull_sup, preserve hf] using d.d

end

variable [FiniteDimensional K Ω]

def packets (v : Template Q A (Submodule K Ω)) : Bool → Submodule K Ω := fun z => packet (site v z)

variable {lo hi : ℤ} {v : Template Q A (Submodule K Ω)} (C : Chain (packets v) lo hi)

/-- Undirected edges are indexed by their left endpoints. -/
def left (z : ℤ) (i : Bool) : ℤ := if i then z else z-1

def tape : Tape Q A (Submodule K C.Γ) where
  u z := pull (C.ev z) (site v (parity z))
  e z i := pull (C.ev (left z i)) (edge v (parity z))

omit [FiniteDimensional K Ω] in
theorem site_succ (z : ℤ) (h₀ : lo ≤ z) (h₁ : z < hi) :
    (tape C).u (z+1) = pull (C.ev z) (site v (parity (z+1))) := by
  funext k
  exact (C.next_le z h₀ h₁ (site v (parity (z+1)) k)
    (Finset.le_sup (f := site v (parity (z+1))) (Finset.mem_univ k))).symm

omit [FiniteDimensional K Ω] in
theorem pair (z : ℤ) (h₀ : lo < z) (h₁ : z < hi) (i : Bool) :
    ∃ f : Ω →ₗ[K] C.Γ, Function.Injective f ∧
      (tape C).u z = pull f (site v (parity z)) ∧
      (tape C).u (z+offset i) = pull f (site v (!(parity z))) ∧
      (tape C).e z i = pull f (edge v (parity z)) ∧
      (tape C).e (z+offset i) (!i) = pull f (edge v (!(parity z))) := by
  have he : left (z+offset i) (!i) = left z i := by
    cases i <;> simp [left,offset]
    omega
  have hl : lo ≤ left z i := by cases i <;> simp [left] <;> omega
  have hh : left z i ≤ hi := by cases i <;> simp [left] <;> omega
  refine ⟨C.ev (left z i), C.marginal _ hl hh, ?_, ?_, rfl, ?_⟩
  · cases i
    · simpa [left] using site_succ C (z-1) (by omega) (by omega)
    · rfl
  · rw [← parity_offset z i]
    cases i
    · rfl
    · exact site_succ C z h₀.le h₁
  · simp only [tape, he, parity_offset]

omit [FiniteDimensional K Ω] in
theorem packets_eq : (fun z => packet ((tape C).u z)) = C.site := by
  funext z
  exact pull_packet (C.ev z) (site v (parity z))

theorem correlation (d : Good M v H ε) (t : ℕ)
    (h₀ : lo ≤ -(t:ℤ)-1) (h₁ : (t:ℤ)+1 ≤ hi) :
    tc H (window t) (fun b => packet ((tape C).u b)) ≤ (2*((t:ℝ)+2))*ε := by
  have hm := Rank.shannon.mi_nonneg (packets v false) (packets v true)
  rw [packets_eq, tc, window, C.interval _ _ h₀ (by omega) h₁]
  exact (mul_le_mul_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (window_size t)) hm).trans
    (mul_le_mul_of_nonneg_left d.indep (by positivity))

theorem local_of_good (d : Good M v H ε) (t : ℕ)
    (h₀ : lo < -(t:ℤ)-1) (h₁ : (t:ℤ)+1 < hi) :
    Local M (tape C) H ε t := by
  have hl (z : ℤ) (hz : z ∈ window t) : lo < z :=
    h₀.trans_le (Finset.mem_Icc.mp hz).1
  have hh (z : ℤ) (hz : z ∈ window t) : z < hi :=
    lt_of_le_of_lt (Finset.mem_Icc.mp hz).2 h₁
  constructor
  · intro z hz
    exact transfer_site (C.marginal z (hl z hz).le (hh z hz).le) (d.single (parity z))
  · intro z hz i
    obtain ⟨f,hf,hu,hw,he,_⟩ := pair C z (hl z hz) (hh z hz) i
    rw [hu, hw, he]
    exact transfer_bridge hf (d.bridge (parity z) i)
  · intro z hz r a c er
    obtain ⟨f,hf,hu,hw,he,hg⟩ := pair C z (hl z hz) (hh z hz) a.s
    rw [hu, hw, he, hg]
    exact transfer_root hf (d.root (parity z) r a c er)
  · intro z hz r a c er
    obtain ⟨f,hf,hu,hw,he,_⟩ := pair C z (hl z hz) (hh z hz) (!a.s)
    rw [hu, hw, he]
    exact transfer_push hf (d.push (parity z) r a c er)
  · intro z hz r a c i er
    obtain ⟨f,hf,hu,hw,he,_⟩ := pair C z (hl z hz) (hh z hz) i
    rw [hu, hw, he]
    exact transfer_tail hf (d.tail (parity z) r a c i er)
  · exact correlation C d t h₀.le h₁.le

omit [FiniteDimensional K Ω] in
theorem initial (M : Machine Q A) (h₀ : lo ≤ 0) (h₁ : 0 ≤ hi) :
    (tape C).total H 0 M.start = seed M v H := by
  have h := C.H_ev 0 h₀ h₁
  apply Finset.sum_congr rfl
  intro c _
  simp only [Tape.bits, Tape.ev, Machine.start, Tape.stack, tape, pull, condH,
    ← Rank.pull_sup, h]
  rfl

end Unfold

variable [FiniteDimensional K Ω]

theorem unfold_template (v : Template Q A (Submodule K Ω)) (d : Good M v H ε)
    (N : ℕ) : ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Module K Γ) (_ : FiniteDimensional K Γ) (T : Tape Q A (Submodule K Γ)),
    (∀ t < N, Local M T H ε t) ∧ T.total H 0 M.start = seed M v H ∧
    ∀ z : ℤ, -(N:ℤ) ≤ z → z ≤ (N:ℤ) → ∀ c,
      H (T.u z (.frame c)) = H (site v (parity z) (.frame c)) := by
  obtain ⟨C⟩ := Chain.exists_chain (Unfold.packets v) (-(N:ℤ)-1) ((N:ℤ)+1) (by omega)
  refine ⟨C.Γ, C.grp, C.mod, C.fin, Unfold.tape C, ?_, ?_, ?_⟩
  · intro t ht
    exact Unfold.local_of_good C d t (by omega) (by omega)
  · exact Unfold.initial C M (by omega) (by omega)
  · intro z h₀ h₁ c
    exact C.H_ev z (by omega) (by omega) _


theorem nonhalting_bound {v : Template Q A (Submodule K Ω)}
    (d : ¬ M.Stops) (nn : 0 ≤ ε) (ok : Good M v H ε) :
    seed M v H ≤ 288*ε := by
  apply sub_nonpos.mp
  apply unbounded_contra (B:=frameSum v H)
  intro n
  obtain ⟨W,g,m,fin,T,path,e,cap⟩ := unfold_template v ok n
  have r := M.runs_inf d n
  refine (le_add_of_nonneg_right (by positivity : 0 ≤ 96*((n:ℝ)+3)*ε)).trans ?_
  rw [← e]
  refine (amplify_path Rank.shannon nn r path).trans ?_
  apply Finset.sum_le_sum
  intro c _
  have loc := M.position r
  unfold Located at loc
  refine (Rank.shannon.cond_le _ _).trans ?_
  rw [cap (M.head n) (by omega) (by omega) c]
  exact frame_cap v Rank.shannon _ _

end Amplify.Rank
