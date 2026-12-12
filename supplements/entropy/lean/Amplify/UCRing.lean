import Amplify.UCAffine

/-!
A presentation sufficient for checking finite matrix identities. The carrier
may have many different codes for the same field element. Inverses are not
needed because the witnesses to the relevant identities are part of the input.
-/
noncomputable section
namespace Amplify.U.RankCE
open Finset Select

structure RingCode (A R : Type) [Primcodable A] [CommRing R] where
  val : A → R
  onto : Function.Surjective val
  add : A → A → A
  mul : A → A → A
  add_pr : Primrec₂ add
  mul_pr : Primrec₂ mul
  eq_pr : PrimrecRel (fun x y => val x = val y)
  add_val : ∀ x y, val (add x y) = val x + val y
  mul_val : ∀ x y, val (mul x y) = val x * val y

def finiteCode (R : Type) [Fintype R] [Primcodable R] [CommRing R] : RingCode R R where
  val := id
  onto := Function.surjective_id
  add := (· + ·)
  mul := (· * ·)
  add_pr := Primrec₂.mk (Primrec.dom_finite _)
  mul_pr := Primrec₂.mk (Primrec.dom_finite _)
  eq_pr := Primrec.eq
  add_val _ _ := rfl
  mul_val _ _ := rfl

namespace Fraction
open Affine

def mul (x y : Entry) : Entry :=
  ((x.1.1 * y.1.1 + x.1.2 * y.1.2, x.1.1 * y.1.2 + x.1.2 * y.1.1),
    (x.2+1)*(y.2+1)-1)

theorem mul_spec (x y : Entry) : value (mul x y) = value x * value y := by
  have h : 1 ≤ (x.2+1)*(y.2+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  simp only [mul,value,Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sub_add_cancel]
  rw [div_mul_div_comm]
  congr 1
  ring

theorem eq_spec (x y : Entry) :
    x.1.1 * (y.2+1) + y.1.2 * (x.2+1) = y.1.1 * (x.2+1) + x.1.2 * (y.2+1) ↔
      value x = value y := by
  rw [← Nat.cast_inj (R:=ℚ),value,value,div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  constructor <;> intro h <;> linarith

private theorem xp : Primrec fun z : Entry × Entry => z.1.1.1 :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
private theorem xn : Primrec fun z : Entry × Entry => z.1.1.2 :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
private theorem xd : Primrec fun z : Entry × Entry => z.1.2 + 1 :=
  Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
private theorem yp : Primrec fun z : Entry × Entry => z.2.1.1 :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
private theorem yn : Primrec fun z : Entry × Entry => z.2.1.2 :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
private theorem yd : Primrec fun z : Entry × Entry => z.2.2 + 1 :=
  Primrec.succ.comp (Primrec.snd.comp Primrec.snd)

private theorem common : Primrec fun z : Entry × Entry => (z.1.2+1)*(z.2.2+1)-1 :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp xd yd) (Primrec.const 1)

theorem plus_pr : Primrec₂ plus := by
  have hp := Primrec.nat_add.comp (Primrec.nat_mul.comp xp yd) (Primrec.nat_mul.comp yp xd)
  have hn := Primrec.nat_add.comp (Primrec.nat_mul.comp xn yd) (Primrec.nat_mul.comp yn xd)
  exact Primrec₂.mk ((hp.pair hn).pair common)

theorem mul_pr : Primrec₂ mul := by
  have hp := Primrec.nat_add.comp (Primrec.nat_mul.comp xp yp) (Primrec.nat_mul.comp xn yn)
  have hn := Primrec.nat_add.comp (Primrec.nat_mul.comp xp yn) (Primrec.nat_mul.comp xn yp)
  exact Primrec₂.mk ((hp.pair hn).pair common)

theorem eq_pr : PrimrecRel (fun x y => value x = value y) := by
  have hl := Primrec.nat_add.comp (Primrec.nat_mul.comp xp yd) (Primrec.nat_mul.comp yn xd)
  have hr := Primrec.nat_add.comp (Primrec.nat_mul.comp yp xd) (Primrec.nat_mul.comp xn yd)
  exact (Primrec.eq.comp hl hr).of_eq fun z => eq_spec z.1 z.2

end Fraction

def rationalCode : RingCode Affine.Entry ℚ where
  val := Affine.value
  onto q := ⟨asCode (d:=1) (fun _ => q) 0, congrFun (rational_asCode (d:=1) (fun _ => q)) 0⟩
  add := Affine.plus
  mul := Fraction.mul
  add_pr := Fraction.plus_pr
  mul_pr := Fraction.mul_pr
  eq_pr := Fraction.eq_pr
  add_val := Affine.plus_spec
  mul_val := Fraction.mul_spec

namespace RingCode

variable {A R X Y : Type} [Primcodable A] [CommRing R] [Primcodable X] [Primcodable Y]
    {C : RingCode A R} {f g : X → R}

def PR (C : RingCode A R) (f : X → R) : Prop :=
  ∃ u : X → A, Primrec u ∧ ∀ x, C.val (u x) = f x

theorem PR.const (C : RingCode A R) (r : R) : C.PR fun _ : X => r := by
  obtain ⟨a,ha⟩ := C.onto r
  exact ⟨_,Primrec.const a,fun _ => ha⟩

theorem PR.comp (h : C.PR f) {t : Y → X} (ht : Primrec t) : C.PR fun y => f (t y) := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨_,hu.comp ht,fun y => he (t y)⟩

theorem PR.add (hf : C.PR f) (hg : C.PR g) : C.PR fun x => f x + g x := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,C.add_pr.comp hu hv,fun x => (C.add_val _ _).trans (congrArg₂ (· + ·) (eu x) (ev x))⟩

theorem PR.mul (hf : C.PR f) (hg : C.PR g) : C.PR fun x => f x * g x := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,C.mul_pr.comp hu hv,fun x => (C.mul_val _ _).trans (congrArg₂ (· * ·) (eu x) (ev x))⟩

theorem PR.eq (hf : C.PR f) (hg : C.PR g) : PrimrecPred fun x => f x = g x := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact (C.eq_pr.comp hu hv).of_eq (fun x => by rw [eu,ev])

theorem PR.ite {p : X → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (hf : C.PR f) (hg : C.PR g) : C.PR fun x => if p x then f x else g x := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,Primrec.ite hp hu hv,fun x => by split <;> simp_all⟩

theorem PR.sum {I : Type} (s : Finset I) {v : X → I → R}
    (h : ∀ i, C.PR (fun x => v x i)) : C.PR fun x => ∑ i ∈ s, v x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PR.const (X:=X) C 0)
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem PR.range {n : X → ℕ} {v : X → ℕ → R} (hn : Primrec n)
    (h : C.PR fun z : X × ℕ => v z.1 z.2) : C.PR fun x => ∑ i ∈ Finset.range (n x), v x i := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨a,ha⟩ := C.onto 0
  let step := fun (x : X) (t : ℕ × A) => C.add t.2 (g (x,t.1))
  have hs : Primrec₂ step := Primrec₂.mk (C.add_pr.comp (Primrec.snd.comp Primrec.snd)
    (hg.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))
  refine ⟨_,Primrec.nat_rec' hn (Primrec.const a) hs,fun x => ?_⟩
  change _ = ∑ i ∈ Finset.range (n x), v x i
  induction n x with
  | zero => simpa using ha
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (C.add_val _ _).trans (congrArg₂ (· + ·) ih (he (x,n)))

end RingCode

theorem all_lt {X : Type} [Primcodable X] {n : X → ℕ} {p : X → ℕ → Prop}
    (hn : Primrec n) (h : PrimrecPred (fun z : X × ℕ => p z.1 z.2)) :
    PrimrecPred fun x => ∀ i < n x, p x i := by
  have hs : PrimrecRel p := h
  exact (hs.swap.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq
    (fun x => by simp [Function.swap])

end Amplify.U.RankCE
