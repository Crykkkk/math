import Amplify.UCRays

/-!
An explicit c.e. interface for actual subsets of ℚ^d. A total computable
enumerator may either emit one rational code or emit nothing at each stage.
Empty sets, repeated outputs, and nonreduced fractions are allowed.
-/
noncomputable section
namespace Amplify.U.Select
open Nat.Partrec (Code)

variable {d : ℕ}

def rational (x : RatCode d) (j : Fin d) : ℚ :=
  ((x j).1.1 - (x j).1.2 : ℚ) / ((x j).2 + 1 : ℚ)

def realify (x : Fin d → ℚ) (j : Fin d) : ℝ := x j

def asCode (q : Fin d → ℚ) : RatCode d :=
  fun j => (((q j).num.toNat, (-(q j).num).toNat), (q j).den - 1)

theorem rational_asCode (q : Fin d → ℚ) : rational (asCode q) = q := by
  funext j
  have hn : (((q j).num.toNat:ℚ) - (-(q j).num).toNat) = (q j).num := by
    exact_mod_cast Int.toNat_sub_toNat_neg (q j).num
  have hd : (((q j).den - 1 : ℕ) : ℚ) + 1 = (q j).den := by
    exact_mod_cast Nat.sub_add_cancel (q j).den_pos
  simp only [rational,asCode,hn,hd,Rat.num_div_den]

theorem realify_rational (x : RatCode d) : realify (rational x) = ratVector x := by
  funext j
  simp [realify,rational,ratVector]

/-- Code-independent semantics of an enumeration by a program with blank stages. -/
def RationalCE (S : Set (Fin d → ℚ)) : Prop :=
  ∃ f : ℕ → Option (RatCode d), Computable f ∧
    ∀ q, q ∈ S ↔ ∃ n x, f n = some x ∧ rational x = q

namespace Cert

theorem emitted_re {α : Type} [Primcodable α] {f : ℕ → Option α} (hf : Computable f) :
    REPred fun x => ∃ n, f n = some x := by
  classical
  let test := fun p : Option α × α => if p.1 = some p.2 then some () else none
  have ht : Primrec test :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.option_some.comp Primrec.snd))
      (Primrec.const (some ())) (Primrec.const none)
  have hs : Computable₂ fun x n => test (f n,x) :=
    Computable₂.mk (ht.to_comp.comp ((hf.comp Computable.snd).pair Computable.fst))
  refine (Partrec.rfindOpt hs).dom_re.of_eq ?_
  intro x
  rw [Nat.rfindOpt_dom]
  simp [test]

/-- The time bound and the proposed output are dovetailed by a single natural. -/
theorem enumerate {α : Type} [Primcodable α] [Inhabited α] (P : α → Prop) (hp : REPred P) :
    ∃ f : ℕ → Option α, Primrec f ∧ ∀ x, P x ↔ ∃ n, f n = some x := by
  classical
  obtain ⟨i,hi⟩ := indexAux P hp
  let read := fun n : ℕ => (Encodable.decode n.unpair.1 : Option α).getD default
  have hr : Primrec read := Primrec.option_getD.comp
    (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const _)
  let run := fun n : ℕ => Code.evaln n.unpair.2 (program i) (serial (read n))
  have ht : Primrec run := Code.primrec_evaln.comp
    (((Primrec.snd.comp Primrec.unpair).pair (Primrec.const (program i))).pair
      (Primrec.encode.comp hr))
  let f := fun n : ℕ => if run n = none then none else some (read n)
  have hf : Primrec f := Primrec.ite (Primrec.eq.comp ht (Primrec.const none))
    (Primrec.const none) (Primrec.option_some.comp hr)
  refine ⟨f,hf,fun x => ?_⟩
  rw [← hi,Part.dom_iff_mem]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hy
    refine ⟨Nat.pair (Encodable.encode x) k,?_⟩
    simp [f,run,read,Option.mem_def.mp hk]
  · rintro ⟨n,hn⟩
    by_cases e : run n = none
    · simp [f,e] at hn
    · have hx : read n = x := by simpa [f,e] using hn
      subst x
      cases hu : run n with
      | none => exact False.elim (e hu)
      | some y => exact ⟨y,Code.evaln_sound hu⟩

end Cert

theorem rationalCE_iff (S : Set (Fin d → ℚ)) :
    RationalCE S ↔ ∃ P : RatCode d → Prop, REPred P ∧ S = rational '' {x | P x} := by
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨_,Cert.emitted_re hf,?_⟩
    ext q
    rw [h]
    constructor
    · rintro ⟨n,x,hn,rfl⟩
      exact ⟨x,⟨n,hn⟩,rfl⟩
    · rintro ⟨x,⟨n,hn⟩,rfl⟩
      exact ⟨n,x,hn,rfl⟩
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨f,hf,h⟩ := Cert.enumerate P hP
    refine ⟨f,hf.to_comp,fun q => ?_⟩
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := (h x).mp hx
      exact ⟨n,x,hn,rfl⟩
    · rintro ⟨n,x,hn,rfl⟩
      exact ⟨x,(h x).mpr ⟨n,hn⟩,rfl⟩

theorem universal_rational_rays (S : Set (Fin d → ℚ)) (h : RationalCE S) :
    ∃ i, Hull (target (universalLanguage d) i) = Hull (realify '' S) ∧
      ∀ q ∈ S, ∃ y : Fin d → ℝ, y ∈ target (universalLanguage d) i ∧
        ∃ c : ℝ, 0 < c ∧ y = c • realify q := by
  obtain ⟨P,hP,rfl⟩ := (rationalCE_iff S).mp h
  obtain ⟨i,hi,hr⟩ := universal_rays P hP
  refine ⟨i,?_,?_⟩
  · rw [Set.image_image, show (fun x : RatCode d => realify (rational x)) = ratVector from
      funext realify_rational]
    exact hi
  · rintro q ⟨x,hx,rfl⟩
    rw [realify_rational]
    exact hr x hx

end Amplify.U.Select
