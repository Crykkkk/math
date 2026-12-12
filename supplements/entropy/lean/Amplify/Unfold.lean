import Amplify.Chain
import Amplify.Tape
import Amplify.Entropy

/-!
Unfold a two-site template on one common finite interval. Each adjacent pair uses
a single edge projection, including for both directions of its edge variables.
-/
noncomputable section
namespace Amplify
open Classical
open ChainGlue

variable {Q A Ω Γ ι : Type} [Fintype Q] [Fintype A] [Fintype Ω] [Fintype Γ]
variable {M : Machine Q A} {ε : ℝ} {μ : Law Ω} {ν : Law Γ}

namespace Unfold

def pull (f : Γ → Ω) (u : ι → Obs Ω) : ι → Obs Γ := fun k => Obs.pull f (u k)

omit [Fintype Γ] [Fintype Ω] in
theorem pull_packet (f : Γ → Ω) (u : Site Q A (Obs Ω)) :
    packet (pull f u) = Obs.pull f (packet u) := by
  unfold packet
  generalize (Finset.univ : Finset (SiteKey Q A)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Obs.pull_sup, ih]
    rfl

variable {u w : Site Q A (Obs Ω)} {e g : Edge Q A (Obs Ω)}
variable {f : Γ → Ω} {i : Bool} {r : Guard Q A} {a : Act Q A} {c : Col}

theorem transfer_site (hf : Pres ν μ f) (d : SiteOK μ.H ε u) :
    SiteOK ν.H ε (pull f u) := by
  constructor
  · simpa only [frameTC, frames, pull, ← Obs.pull_sup, hf.H] using d.tc
  · rw [pull_packet]
    simpa only [condH, frames, pull, ← Obs.pull_sup, hf.H] using d.all
  · intro j q
    simpa only [condH, pull, ← Obs.pull_sup, hf.H] using d.state j q
  · intro j i a
    simpa only [condH, pull, ← Obs.pull_sup, hf.H] using d.digit j i a
  · intro j i
    simpa only [condH, pull, ← Obs.pull_sup, hf.H] using d.aux j i

section
omit [Fintype Q] [Fintype A]

theorem transfer_bridge (hf : Pres ν μ f) (d : BridgeOK μ.H ε u w e i) :
    BridgeOK ν.H ε (pull f u) (pull f w) (pull f e) i := by
  constructor
  · intro j
    simpa only [condH, pull, ← Obs.pull_sup, hf.H] using d.d j
  · intro j
    simpa only [condH, pull, ← Obs.pull_sup, hf.H] using d.l j

theorem transfer_root (hf : Pres ν μ f) (d : RootOK μ.H ε u w e g r a c) :
    RootOK ν.H ε (pull f u) (pull f w) (pull f e) (pull f g) r a c := by
  constructor
  · simpa only [mi, src, pairAt, pull, ← Obs.pull_sup, hf.H] using d.jointMI
  · simpa only [condH, frames, pull, ← Obs.pull_sup, hf.H] using d.jointFD
  · simpa only [condH, src, guardPair, pairAt, test, pull, ← Obs.pull_sup, hf.H] using d.decode
  · simpa only [condH, guardPair, pairAt, test, pull, ← Obs.pull_sup, hf.H] using d.state
  · simpa only [condH, guardPair, pairAt, test, pull, ← Obs.pull_sup, hf.H] using d.newTop
  · simpa only [condH, guardPair, pairAt, test, pull, ← Obs.pull_sup, hf.H] using d.oldTop
  · simpa only [condH, pull, ← Obs.pull_sup, hf.H] using d.firstD
  · intro he
    simpa only [condH, guardPair, pairAt, test, pull, ← Obs.pull_sup, hf.H] using d.emptyPop he
  · intro he
    simpa only [condH, guardPair, pairAt, pairD, test, pull, ← Obs.pull_sup, hf.H] using
      d.nonemptyPop he

theorem transfer_push (hf : Pres ν μ f) (d : PushOK μ.H ε u w e r a c) :
    PushOK ν.H ε (pull f u) (pull f w) (pull f e) r a c := by
  simpa only [PushOK, condH, guardPair, pairAt, pairD, test, pull, ← Obs.pull_sup, hf.H] using d

theorem transfer_tail (hf : Pres ν μ f) (d : TailOK μ.H ε u w e r c i) :
    TailOK ν.H ε (pull f u) (pull f w) (pull f e) r c i := by
  constructor
  · simpa only [mi, src, pairAt, pull, ← Obs.pull_sup, hf.H] using d.maskMI
  · simpa only [condH, frames, pull, ← Obs.pull_sup, hf.H] using d.maskFD
  · intro b
    simpa only [condH, pairL, pairR, pairAt, pull, ← Obs.pull_sup, hf.H] using d.digit b
  · simpa only [condH, pairL, pairD, pairAt, pull, ← Obs.pull_sup, hf.H] using d.d

end

def packets (v : Template Q A (Obs Ω)) : Bool → Obs Ω := fun z => packet (site v z)

variable {lo hi : ℤ} {v : Template Q A (Obs Ω)} (C : Chain μ (packets v) lo hi)

/-- Undirected edges are indexed by their left endpoints. -/
def left (z : ℤ) (i : Bool) : ℤ := if i then z else z-1

def tape : Tape Q A (Obs C.Γ) where
  u z := pull (C.ev z) (site v (parity z))
  e z i := pull (C.ev (left z i)) (edge v (parity z))

theorem site_succ (z : ℤ) (h₀ : lo ≤ z) (h₁ : z < hi) :
    (tape C).u (z+1) = pull (C.ev z) (site v (parity (z+1))) := by
  funext k
  exact (C.next_le z h₀ h₁ (site v (parity (z+1)) k)
    (Finset.le_sup (f := site v (parity (z+1))) (Finset.mem_univ k))).symm

theorem pair (z : ℤ) (h₀ : lo < z) (h₁ : z < hi) (i : Bool) :
    ∃ f : C.Γ → Ω, Pres C.law μ f ∧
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

theorem packets_eq : (fun z => packet ((tape C).u z)) = C.site := by
  funext z
  exact pull_packet (C.ev z) (site v (parity z))

theorem correlation (d : Good M v μ.H ε) (t : ℕ)
    (h₀ : lo ≤ -(t:ℤ)-1) (h₁ : (t:ℤ)+1 ≤ hi) :
    tc C.law.H (window t) (fun b => packet ((tape C).u b)) ≤ (2*((t:ℝ)+2))*ε := by
  have hm := μ.shannon.mi_nonneg (packets v false) (packets v true)
  rw [packets_eq, tc, window, C.interval _ _ h₀ (by omega) h₁]
  exact (mul_le_mul_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (window_size t)) hm).trans
    (mul_le_mul_of_nonneg_left d.indep (by positivity))

theorem local_of_good (d : Good M v μ.H ε) (t : ℕ)
    (h₀ : lo < -(t:ℤ)-1) (h₁ : (t:ℤ)+1 < hi) :
    Local M (tape C) C.law.H ε t := by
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

theorem initial (M : Machine Q A) (h₀ : lo ≤ 0) (h₁ : 0 ≤ hi) :
    (tape C).total C.law.H 0 M.start = seed M v μ.H := by
  have h := C.H_ev 0 h₀ h₁
  apply Finset.sum_congr rfl
  intro c _
  simp only [Tape.bits, Tape.ev, Machine.start, Tape.stack, tape, pull, condH,
    ← Obs.pull_sup, h]
  rfl

end Unfold

theorem unfold_template (v : Template Q A (Obs Ω)) (μ : Law Ω) (d : Good M v μ.H ε)
    (N : ℕ) : ∃ (Γ : Type) (_ : Fintype Γ) (ν : Law Γ) (T : Tape Q A (Obs Γ)),
    (∀ t < N, Local M T ν.H ε t) ∧ T.total ν.H 0 M.start = seed M v μ.H ∧
    ∀ z : ℤ, -(N:ℤ) ≤ z → z ≤ (N:ℤ) → ∀ c,
      ν.H (T.u z (.frame c)) = μ.H (site v (parity z) (.frame c)) := by
  obtain ⟨C⟩ := Chain.exists_chain μ (Unfold.packets v) (-(N:ℤ)-1) ((N:ℤ)+1) (by omega)
  refine ⟨C.Γ, C.fin, C.law, Unfold.tape C, ?_, ?_, ?_⟩
  · intro t ht
    exact Unfold.local_of_good C d t (by omega) (by omega)
  · exact Unfold.initial C M (by omega) (by omega)
  · intro z h₀ h₁ c
    exact C.H_ev z (by omega) (by omega) _

end Amplify
