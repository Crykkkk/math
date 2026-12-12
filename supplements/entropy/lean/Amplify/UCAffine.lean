import Amplify.UCRational

/-!
Fixed rational affine functions of a finite collection of primitive-recursive
natural-valued statistics. The argument does not require a computable ordering
of the finite label type J or a canonical reduced-fraction algorithm.
-/
noncomputable section
namespace Amplify.U.Select
open Finset

namespace Affine
variable {B : Type} [Primcodable B]

abbrev Entry := (ℕ × ℕ) × ℕ

def value (x : Entry) : ℚ := ((x.1.1:ℚ) - x.1.2) / ((x.2:ℚ) + 1)

def Coded (f : B → ℚ) : Prop :=
  ∃ g : B → Entry, Primrec g ∧ ∀ b, value (g b) = f b

theorem const (q : ℚ) : Coded fun _ : B => q := by
  let v : Fin 1 → ℚ := fun _ => q
  exact ⟨_, Primrec.const (asCode v 0), fun _ => congrFun (rational_asCode v) 0⟩

theorem mul_nat {f : B → ℚ} {m : B → ℕ} (hf : Coded f) (hm : Primrec m) :
    Coded fun b => f b * m b := by
  obtain ⟨g,hg,he⟩ := hf
  let h := fun b => (((g b).1.1 * m b, (g b).1.2 * m b), (g b).2)
  have hh : Primrec h :=
    ((Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp hg)) hm).pair
      (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp hg)) hm)).pair
        (Primrec.snd.comp hg)
  refine ⟨h,hh,fun b => ?_⟩
  change value (h b) = f b * (m b : ℚ)
  rw [← he b]
  simp only [h,value,Nat.cast_mul]
  ring

def plus (x y : Entry) : Entry :=
  ((x.1.1 * (y.2 + 1) + y.1.1 * (x.2 + 1),
    x.1.2 * (y.2 + 1) + y.1.2 * (x.2 + 1)),(x.2+1)*(y.2+1)-1)

theorem plus_spec (x y : Entry) : value (plus x y) = value x + value y := by
  have hx : (x.2:ℚ) + 1 ≠ 0 := by positivity
  have hy : (y.2:ℚ) + 1 ≠ 0 := by positivity
  have h : 1 ≤ (x.2+1)*(y.2+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  simp only [plus,value,Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    sub_add_cancel]
  field_simp
  ring

theorem add {f g : B → ℚ} (hf : Coded f) (hg : Coded g) :
    Coded fun b => f b + g b := by
  obtain ⟨x,hx,ex⟩ := hf
  obtain ⟨y,hy,ey⟩ := hg
  have dx := Primrec.succ.comp (Primrec.snd.comp hx)
  have dy := Primrec.succ.comp (Primrec.snd.comp hy)
  have hp := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp hx)) dy)
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp hy)) dx)
  have hn := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp hx)) dy)
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp hy)) dx)
  have hd := Primrec.nat_sub.comp (Primrec.nat_mul.comp dx dy) (Primrec.const 1)
  refine ⟨fun b => plus (x b) (y b), (hp.pair hn).pair hd,fun b => ?_⟩
  rw [plus_spec,ex,ey]

theorem sum {J : Type} {f : B → J → ℚ} (h : ∀ j, Coded (fun b => f b j)) (s : Finset J) :
    Coded fun b => ∑ j ∈ s, f b j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (B:=B) 0)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact add (h j) ih

theorem image [Inhabited B] {d : ℕ} {ok : B → Prop} {f : B → Fin d → ℚ}
    (p : PrimrecPred ok) (hc : ∀ i, Coded (fun b => f b i)) :
    RationalCE (f '' {b | ok b}) := by
  choose g hg he using hc
  let P := fun x : RatCode d => ∃ b, ok b ∧ ∀ i, x i = g i b
  have hp : REPred P := by
    apply Cert.exists_re (p := fun a : RatCode d × B =>
      ok a.2 ∧ ∀ i, a.1 i = g i a.2)
    refine (p.comp Primrec.snd).and (Cert.finite_all (fun j => ?_))
    exact Primrec.eq.comp ((Cert.get_pr j).comp Primrec.fst) ((hg j).comp Primrec.snd)
  refine (rationalCE_iff _).mpr ⟨P,hp,?_⟩
  ext q
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨fun i => g i b, ⟨b,hb,fun _ => rfl⟩, funext fun i => he i b⟩
  · rintro ⟨x,⟨b,hb,hx⟩,rfl⟩
    refine ⟨b,hb,funext fun i => ?_⟩
    change f b i = value (x i)
    rw [hx,he]

end Affine

theorem rationalCE_affine {B : Type} [Primcodable B] [Inhabited B] {J : Type} [Fintype J]
    {d : ℕ} {ok : B → Prop} {f : B → J → ℕ} (p : PrimrecPred ok)
    (hf : ∀ j, Primrec (fun b => f b j)) (M : Fin d → J → ℚ) (a : Fin d → ℚ) :
    RationalCE ((fun b i => a i + ∑ j, M i j * (f b j : ℚ)) '' {b | ok b}) := by
  apply Affine.image p
  intro i
  exact Affine.add (Affine.const (a i))
    (Affine.sum (f:=fun b j => M i j * (f b j:ℚ))
      (fun j => Affine.mul_nat (Affine.const (M i j)) (hf j)) Finset.univ)

end Amplify.U.Select
