import Amplify.EmpiricalCode
import Mathlib.Computability.Halting

/-! The integer certificate comparison is primitive recursive. Unbounded
enumeration of its finite witnesses therefore semidecides failure. -/
namespace Amplify.Empirical
open Primrec

private theorem pow_prim : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem sum_prim : Primrec (List.sum : List ℕ → ℕ) := by
  have step : Primrec₂ fun (_ : List ℕ) (z : ℕ × ℕ) => z.1 + z.2 :=
    Primrec₂.mk (nat_add.comp (fst.comp snd) (snd.comp snd))
  refine (Primrec.list_foldr Primrec.id (const 0) step).of_eq ?_
  intro l
  change l.foldr (· + ·) 0 = l.sum
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem prod_prim : Primrec (List.prod : List ℕ → ℕ) := by
  have step : Primrec₂ fun (_ : List ℕ) (z : ℕ × ℕ) => z.1 * z.2 :=
    Primrec₂.mk (nat_mul.comp (fst.comp snd) (snd.comp snd))
  refine (Primrec.list_foldr Primrec.id (const 1) step).of_eq ?_
  intro l
  change l.foldr (· * ·) 1 = l.prod
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem weight_prim : Primrec₂ weight :=
  Primrec₂.mk ((list_getD 0).comp (fst.comp (snd.comp fst)) snd)

private theorem denom_prim : Primrec denom :=
  sum_prim.comp (Primrec.list_map (list_range.comp fst) weight_prim)

section
variable {X : Type} [Primcodable X] {t : X → TapeData} {s : X → List ℕ} {x : X → ℕ}

private theorem value_prim (ht : Primrec t) (hs : Primrec s) (hx : Primrec x) :
    Primrec (fun u => value (t u) (s u) (x u)) := by
  have hrow := (list_getD ([] : List ℕ)).comp (snd.comp (snd.comp ht)) hx
  exact Primrec.list_map hs (Primrec₂.mk ((list_getD 0).comp (hrow.comp fst) snd))

private theorem freq_prim (ht : Primrec t) (hs : Primrec s) (hx : Primrec x) :
    Primrec (fun u => freq (t u) (s u) (x u)) := by
  have h := value_prim ht hs hx
  refine sum_prim.comp (Primrec.list_map (list_range.comp (fst.comp ht)) ?_)
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp (h.comp fst) (value_prim (ht.comp fst) (hs.comp fst) snd))
    (weight_prim.comp (ht.comp fst) snd) (const 0)

private theorem prodOne_prim (ht : Primrec t) (hs : Primrec s) :
    Primrec (fun u => prodOne (t u) (s u)) :=
  prod_prim.comp (Primrec.list_map (list_range.comp (fst.comp ht))
    (Primrec₂.mk (pow_prim.comp (freq_prim (ht.comp fst) (hs.comp fst) snd)
      (weight_prim.comp (ht.comp fst) snd))))

end

private theorem lower_prim : Primrec₂ lower :=
  Primrec₂.mk (prod_prim.comp (Primrec.list_map snd
    (Primrec₂.mk (prodOne_prim (fst.comp fst) snd))))

private theorem upper_prim : Primrec₂ upper :=
  Primrec₂.mk (pow_prim.comp (denom_prim.comp fst)
    (nat_mul.comp (denom_prim.comp fst) (list_length.comp snd)))

theorem check_prim : Primrec₂ check := by
  have pos : Primrec (fun u : EncodedInequality × TapeData => u.1.2.1) := fst.comp (snd.comp fst)
  have neg : Primrec (fun u : EncodedInequality × TapeData => u.1.2.2) := snd.comp (snd.comp fst)
  have a := nat_mul.comp (upper_prim.comp snd pos) (lower_prim.comp snd neg)
  have b := nat_mul.comp (upper_prim.comp snd neg) (lower_prim.comp snd pos)
  exact Primrec₂.mk (Primrec.and.comp
    (nat_lt.comp (const 0) (denom_prim.comp snd)).decide (nat_lt.comp a b).decide)

theorem re_search : REPred (fun F => ∃ t, check F t = true) := by
  let decode (n : ℕ) := (Encodable.decode (α := TapeData) n).getD default
  have hd : Primrec decode := Primrec.option_getD.comp Primrec.decode (const default)
  have h : Partrec fun F => Nat.rfind (fun n => Part.some (check F (decode n))) :=
    Partrec.rfind ((check_prim.comp fst (hd.comp snd)).to_comp.partrec.to₂)
  apply h.dom_re.of_eq
  intro F
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n,hc,_⟩
    exact ⟨decode n,(Part.mem_some_iff.mp hc).symm⟩
  · rintro ⟨t,ht⟩
    refine ⟨Encodable.encode t,Part.mem_some_iff.mpr ?_,fun {_} _ => trivial⟩
    unfold decode
    rw [Encodable.encodek]
    exact ht.symm

end Amplify.Empirical
