import Amplify.IndexLift

/-! Sharp converse for the actual graph. Every original variable pays only
its own loss, even with correlated pads. -/
noncomputable section
namespace Amplify.Index
open Classical

theorem read_bound {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A]
    (μ : Law Ω) (v : Ω → A) : μ.H (Obs.read v) ≤ Real.log (Fintype.card A) := by
  rw [← CQ.selfH_push]
  simpa using gibbs (CQ.push μ v) (fun _ => 1) (by simp) (by simp)
    (Fintype.card A) (by positivity) (by simp)

theorem free_law {I A : Type} [Fintype I] [Fintype A] [Nonempty A] {G : Graph I}
    {S : Finset (I → A)} (s : Free G S) (sn : 0 < S.card) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (v : I → Obs Ω),
      (∀ i, v i ≤ (G i).sup v) ∧ (∀ i, μ.H (v i) ≤ Real.log (Fintype.card A)) ∧
      μ.H (Finset.univ.sup v) = Real.log S.card := by
  letI : Nonempty ↥S := Finset.card_pos.mp sn |>.to_subtype
  let v : I → Obs ↥S := fun i => Obs.read fun x => x.val i
  let μ := Law.uniform ↥S
  refine ⟨↥S,inferInstance,μ,v,?_,fun i => read_bound μ (fun x => x.val i),?_⟩
  · intro i x y h
    exact s x.property y.property i ((CQ.rel_fin_sup _ _ _ _).mp h)
  · have point (x y : ↥S) : Obs.rel (Finset.univ.sup v) x y ↔ x = y := by
      rw [CQ.rel_fin_sup]
      exact ⟨fun h => Subtype.ext (funext fun i => h i (Finset.mem_univ _)),
        fun e i _ => by subst y; exact Obs.rfl_rel _ _⟩
    have m (x : ↥S) : μ.mass (Finset.univ.sup v) x = (S.card:ℝ)⁻¹ := by
      simp [μ, Law.mass, point, Law.uniform]
    simp only [Law.H,m,Real.log_inv,neg_neg,← Finset.sum_mul, μ.total,one_mul]

namespace Lift
variable {R W L : Type} [Fintype R] {k : ℕ}
variable [SemilatticeSup L] [OrderBot L]
variable (D : Demand R W k) (v : V R W k → L)
def orig : L := Finset.univ.sup fun r => v (root r)
def req (r : R) (i : Fin (k+1)) : L := (side D r i).sup v
def terminal (r : R) (i : Fin (k+1)) : L := (stage D r i).sup v

variable {D v} {h : L → ℝ} {t : ℝ}

theorem root_le (r : R) : v (root r) ≤ orig v :=
  Finset.le_sup (f := fun r => v (root r)) (Finset.mem_univ r)

theorem wire_le (rule : ∀ i, v i ≤ (graph D i).sup v) (w : W) :
    v (wire w) ≤ orig v := by
  have a := rule (wire w)
  simp only [wire, graph, Finset.sup_image] at a
  exact a

theorem req_le (rule : ∀ i, v i ≤ (graph D i).sup v) (r : R) (i : Fin (k+1)) :
    req D v r i ≤ orig v := by
  apply Finset.sup_le
  intro a ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  cases b with
  | inl b => exact root_le b
  | inr b => exact wire_le rule b

theorem stages (sh : Shannon h)
    (rule : ∀ i, v i ≤ (graph D i).sup v) (cap : ∀ i, h (v i) ≤ t)
    (r : R) (i : Fin (k+1)) :
    ∃ (us : List L) (p : L),
      Chain h t (orig v) us (terminal D v r i) p ∧
      us.length = i.val + 1 ∧
      (∀ j : Fin (k+1), j.val ≤ i.val → req D v r j ∈ us) ∧
      (∀ j : Fin k, j.val < i.val →
        v (box r j) ≤ orig v ⊔ p ∧ v (pad r j) ≤ orig v ⊔ p) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨[req D v r 0],⊥,?_,rfl,?_,?_⟩
    · unfold terminal; rw [stage_zero]
      exact Chain.start (req_le rule _ _)
    · intro j hj
      have eq : j = 0 := by simpa using hj
      simp [eq]
    · simp
  | succ i ih =>
    obtain ⟨us,p,c,len,mem,prev⟩ := ih
    have b : v (box r i) ≤ terminal D v r i.castSucc ⊔ v (pad r i) := by
      have a := rule (box r i)
      simpa only [box, graph, Finset.sup_insert, sup_comm, terminal] using a
    have q : v (pad r i) ≤ v (box r i) ⊔ req D v r i.succ := by
      have a := rule (pad r i)
      simpa only [pad,graph, Finset.sup_insert, req] using a
    refine ⟨req D v r i.succ :: us, v (pad r i) ⊔ p, ?_, ?_, ?_, ?_⟩
    · simp only [terminal,stage_succ,Finset.sup_insert,Finset.sup_singleton]
      exact c.step (req_le rule _ _) b q (cap _) (cap _)
    · simp [len]
    · intro j hj
      apply List.mem_cons.mpr
      by_cases e : j = i.succ
      · simp [e]
      · have ne : j.val ≠ i.val + 1 := fun h => e (Fin.ext h)
        exact Or.inr (mem j (by simp only [Fin.val_succ, Fin.coe_castSucc] at hj ⊢; omega))
    · intro j hj
      have up : orig v ⊔ p ≤ orig v ⊔ (v (pad r i) ⊔ p) :=
        sup_le_sup le_rfl le_sup_right
      by_cases e : j = i
      · subst j
        have x := (c.invariants sh (root_le r)).1
        have pc : v (pad r i) ≤ orig v ⊔ (v (pad r i) ⊔ p) :=
          le_sup_left.trans le_sup_right
        exact ⟨b.trans (sup_le (x.trans up) pc),pc⟩
      · have pr := prev j (by simp at hj ⊢; omega)
        exact ⟨pr.1.trans up,pr.2.trans up⟩


variable [Fintype W]

theorem sharp_converse (sh : Shannon h)
    (rule : ∀ i, v i ≤ (graph D i).sup v) (cap : ∀ i, h (v i) ≤ t) :
    ∃ δ : R → ℝ, (∀ r, 0 ≤ δ r) ∧
      (∀ r i, condH h (v (root r)) (req D v r i) ≤ δ r) ∧
      h (Finset.univ.sup v) + (∑ r, δ r) ≤
        h (orig v) + k * (Fintype.card R:ℝ) * t := by
  choose us p e using fun r => stages sh rule cap r (Fin.last k)
  let δ := fun r => (k:ℝ)*t - condH h (p r) (orig v)
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro r
    have a := ((e r).1.invariants sh (root_le r)).2.1
    apply sub_nonneg.mpr
    simpa [(e r).2.1] using a
  · intro r i
    have mem := (e r).2.2.1 i (by simp; omega)
    have b := (e r).1.bound sh (root_le r) (rule (root r)) mem
    simpa [δ,(e r).2.1] using b
  · have up : Finset.univ.sup v ≤ Finset.univ.sup p ⊔ orig v := by
      apply Finset.sup_le
      rintro (r | (w | ⟨r,i,a⟩)) _
      · exact (root_le r).trans le_sup_right
      · exact (wire_le rule w).trans le_sup_right
      · have q := (e r).2.2.2 i (by simp)
        have g : orig v ⊔ p r ≤ Finset.univ.sup p ⊔ orig v :=
          sup_le le_sup_right ((Finset.le_sup (f := p) (Finset.mem_univ r)).trans le_sup_left)
        cases a
        · exact q.2.trans g
        · exact q.1.trans g
    have b := cond_sup_sum sh Finset.univ p (orig v)
    unfold condH at b
    simp only [δ,condH,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at b ⊢
    linarith [sh.mono up]

theorem necessary {r : ℕ} (hc : Saves (graph D) (r + k * Fintype.card R)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (v : V R W k → Obs Ω)
      (t : ℝ) (δ : R → ℝ),
      (∀ w, v (wire w) ≤ orig v) ∧ (∀ i, μ.H (v i) ≤ t) ∧
      (∀ a, 0 ≤ δ a) ∧
      (∀ a i, condH μ.H (v (root a)) (req D v a i) ≤ δ a) ∧
      (r:ℝ)*t + (∑ a, δ a) < μ.H (orig v) := by
  obtain ⟨A,fa,ga,S,fs,lt⟩ := wins_of_saves hc
  have hp : 0 < Fintype.card A ^ (r + k * Fintype.card R) := by positivity
  obtain ⟨Ω,fo,μ,v,rule,cap,eq⟩ := free_law fs (hp.trans lt)
  obtain ⟨δ,nn,dem,b⟩ := sharp_converse μ.shannon rule cap
  refine ⟨Ω,fo,μ,v,Real.log (Fintype.card A),δ,wire_le rule,cap,nn,dem,?_⟩
  have a := Real.log_lt_log (Nat.cast_pos (α := ℝ) |>.mpr hp)
    (Nat.cast_lt (α := ℝ) |>.mpr lt)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_mul] at a
  linarith

end Lift
end Amplify.Index
