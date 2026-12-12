import Amplify.UCRankData

/-! The three families of matrix equations are primitive-recursively checkable. -/
noncomputable section
namespace Amplify.U.RankCE
open Classical Finset RingCode
set_option maxHeartbeats 600000

variable {A K R : Type} [Primcodable A] [CommRing R] [Fintype K]

theorem dim_pr (s : Finset K) : Primrec fun x : Data K A => dim x s :=
  Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) (Primrec.const (Fintype.equivFin _ s))

theorem row_pr (s : Finset K) : Primrec fun x : Data K A => row x s :=
  Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (Fintype.equivFin _ s))

theorem pair_pr (s : Finset K) (i : K) :
    Primrec fun x : Data K A => (row x s).2.2 (Fintype.equivFin K i) :=
  Primrec.fin_app.comp (Primrec.snd.comp (Primrec.snd.comp (row_pr s)))
    (Primrec.const (Fintype.equivFin K i))

variable [Inhabited A] (C : RingCode A R)
variable {X : Type} [Primcodable X] {p : X → Data K A} {j l : X → ℕ}

theorem entry_pr {t : X → Table A} (ht : Primrec t) (hj : Primrec j) (hl : Primrec l) :
    C.PR fun x => C.val (atEntry (t x) (j x) (l x)) := by
  have hr := Primrec.option_getD.comp (Primrec.list_getElem?.comp ht hj) (Primrec.const [])
  exact ⟨_,Primrec.option_getD.comp (Primrec.list_getElem?.comp hr hl)
    (Primrec.const default),fun _ => rfl⟩

theorem U_pr (s : Finset K) (hp : Primrec p) (hj : Primrec j) (hl : Primrec l) :
    C.PR fun x => U C (p x) s (j x) (l x) :=
  entry_pr C (Primrec.fst.comp ((row_pr s).comp hp)) hj hl

theorem W_pr (s : Finset K) (hp : Primrec p) (hj : Primrec j) (hl : Primrec l) :
    C.PR fun x => W C (p x) s (j x) (l x) :=
  entry_pr C (Primrec.fst.comp (Primrec.snd.comp ((row_pr s).comp hp))) hj hl

theorem F_pr (s : Finset K) (i : K) (hp : Primrec p) (hj : Primrec j) (hl : Primrec l) :
    C.PR fun x => F C (p x) s i (j x) (l x) :=
  entry_pr C (Primrec.fst.comp ((pair_pr s i).comp hp)) hj hl

theorem G_pr (s : Finset K) (i : K) (hp : Primrec p) (hj : Primrec j) (hl : Primrec l) :
    C.PR fun x => G C (p x) s i (j x) (l x) :=
  entry_pr C (Primrec.snd.comp ((pair_pr s i).comp hp)) hj hl

private theorem inv_pr (s : Finset K) :
    PrimrecPred fun x : Data K A => ∀ j < dim x s, ∀ l < dim x s,
      (∑ z ∈ range x.1, U C x s j z * W C x s z l) = if j = l then 1 else 0 := by
  apply all_lt (dim_pr s)
  apply all_lt ((dim_pr s).comp Primrec.fst)
  have hp : Primrec fun t : ((Data K A × ℕ) × ℕ) × ℕ => t.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hj : Primrec fun t : (Data K A × ℕ) × ℕ => t.1.2 :=
    Primrec.snd.comp Primrec.fst
  apply PR.eq (C:=C)
  · apply PR.range (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    exact (U_pr C s hp (hj.comp Primrec.fst) Primrec.snd).mul
      (W_pr C s hp Primrec.snd (Primrec.snd.comp Primrec.fst))
  · exact PR.ite (Primrec.eq.comp hj Primrec.snd) (PR.const C 1) (PR.const C 0)

private theorem inc_pr (s : Finset K) (i : K) :
    PrimrecPred fun x : Data K A => ∀ j < dim x {i}, ∀ z < x.1,
      U C x {i} j z = ∑ l ∈ range (dim x s), F C x s i j l * U C x s l z := by
  apply all_lt (dim_pr {i})
  apply all_lt (Primrec.fst.comp Primrec.fst)
  have hp : Primrec fun t : (Data K A × ℕ) × ℕ => t.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hj : Primrec fun t : (Data K A × ℕ) × ℕ => t.1.2 :=
    Primrec.snd.comp Primrec.fst
  apply PR.eq (U_pr C {i} hp hj Primrec.snd)
  apply PR.range ((dim_pr s).comp hp)
  exact (F_pr C s i (hp.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd).mul
    (U_pr C s (hp.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst))

private theorem span_pr (s : Finset K) :
    PrimrecPred fun x : Data K A => ∀ j < dim x s, ∀ z < x.1,
      U C x s j z = ∑ i ∈ s, ∑ l ∈ range (dim x {i}), G C x s i j l * U C x {i} l z := by
  apply all_lt (dim_pr s)
  apply all_lt (Primrec.fst.comp Primrec.fst)
  have hp : Primrec fun t : (Data K A × ℕ) × ℕ => t.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hj : Primrec fun t : (Data K A × ℕ) × ℕ => t.1.2 :=
    Primrec.snd.comp Primrec.fst
  apply PR.eq (U_pr C s hp hj Primrec.snd)
  apply PR.sum s
  intro i
  apply PR.range ((dim_pr {i}).comp hp)
  exact (G_pr C s i (hp.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd).mul
    (U_pr C {i} (hp.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst))

theorem ok_pr (K : Type) [Fintype K] : PrimrecPred (Ok (K:=K) C) := by
  unfold Ok Checks
  refine (Select.Cert.finite_all (inv_pr C)).and (PrimrecPred.and ?_
    (Select.Cert.finite_all (span_pr C)))
  apply Select.Cert.finite_all
  intro s
  apply Select.Cert.finite_all
  intro i
  by_cases hi : i ∈ s
  · exact (inc_pr C s i).of_eq (fun _ => by simp [hi])
  · exact (Primrec.eq.comp (Primrec.const (α:=Data K A) true) (Primrec.const true)).of_eq
      (fun _ => by simp [hi])

end Amplify.U.RankCE
