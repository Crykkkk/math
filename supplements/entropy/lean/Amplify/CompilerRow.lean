import Amplify.CompilerData
import Amplify.Entropy

/-! Signed expansion of the local rows into an encoded information inequality.
Every row contributes only lists of natural numbers. Empty joint observations
are dropped. Deduplicating the header preserves all coordinate names. -/
namespace Amplify.Raw
open Primrec

private abbrev Terms := List (List ℕ)

def rowPlus (t : Row) : Terms :=
  let x := t.2.2.1
  let y := t.2.2.2.1
  let z := t.2.2.2.2
  cond t.1 [x,y,z] (cond t.2.1 [x,y] [x ++ y])

def rowMinus (t : Row) : Terms :=
  let x := t.2.2.1
  let y := t.2.2.2.1
  let z := t.2.2.2.2
  cond t.1 [x ++ y ++ z] (cond t.2.1 [x ++ y] [y])

def stripEmpty (ts : Terms) : Terms := ts.filter fun s => decide (s ≠ [])

def scaledTerms (n : ℕ) (p r : Terms) : Terms := (List.replicate n p).flatten ++ r

def package (p n : Terms) : EncodedInequality :=
  ((0 :: (p ++ n).flatten).dedup,p,n)

def output (l r : Rows) : EncodedInequality :=
  package
    (stripEmpty (scaledTerms 288 (l.flatMap rowPlus) (r.flatMap rowMinus)))
    (stripEmpty (scaledTerms 288 (l.flatMap rowMinus) (r.flatMap rowPlus)))

private theorem package_wf (p n : Terms) :
    (package (stripEmpty p) (stripEmpty n)).WellFormed := by
  constructor
  · have hz : 0 ∈ (package (stripEmpty p) (stripEmpty n)).1 := by simp [package]
    exact List.ne_nil_of_mem hz
  · intro s hs
    refine ⟨of_decide_eq_true (List.mem_filter.mp hs).2, ?_⟩
    intro i hi
    exact List.mem_dedup.mpr (List.mem_cons.mpr (.inr (List.mem_flatten.mpr
      ⟨s,List.mem_append.mpr (.inl hs),hi⟩)))
  · intro s hs
    refine ⟨of_decide_eq_true (List.mem_filter.mp hs).2, ?_⟩
    intro i hi
    exact List.mem_dedup.mpr (List.mem_cons.mpr (.inr (List.mem_flatten.mpr
      ⟨s,List.mem_append.mpr (.inr hs),hi⟩)))

theorem output_wf (l r : Rows) : (output l r).WellFormed := package_wf _ _

private theorem rowPlus_prim : Primrec rowPlus := by
  have hx : Primrec fun t : Row => t.2.2.1 := fst.comp (snd.comp snd)
  have hy : Primrec fun t : Row => t.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hz : Primrec fun t : Row => t.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact Primrec.cond fst
    (list_cons.comp hx (list_cons.comp hy (list_cons.comp hz (const []))))
    (Primrec.cond (fst.comp snd)
      (list_cons.comp hx (list_cons.comp hy (const [])))
      (list_cons.comp (list_append.comp hx hy) (const [])))

private theorem rowMinus_prim : Primrec rowMinus := by
  have hx : Primrec fun t : Row => t.2.2.1 := fst.comp (snd.comp snd)
  have hy : Primrec fun t : Row => t.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hz : Primrec fun t : Row => t.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact Primrec.cond fst
    (list_cons.comp (list_append.comp (list_append.comp hx hy) hz) (const []))
    (Primrec.cond (fst.comp snd)
      (list_cons.comp (list_append.comp hx hy) (const []))
      (list_cons.comp hy (const [])))

theorem mem_nat_prim {α : Type} [Primcodable α] {i : α → ℕ} {s : α → List ℕ}
    (hi : Primrec i) (hs : Primrec s) : PrimrecPred fun a => i a ∈ s a :=
  (Primrec.nat_lt.comp (list_idxOf.comp hi hs) (list_length.comp hs)).of_eq
    fun _ => List.idxOf_lt_length_iff

theorem dedup_prim : Primrec (List.dedup : List ℕ → List ℕ) := by
  let step (_ : List ℕ) (p : ℕ × List ℕ × List ℕ) :=
    if p.1 ∈ p.2.1 then p.2.2 else p.1 :: p.2.2
  have h : Primrec₂ step := by
    apply Primrec₂.mk
    exact Primrec.ite (mem_nat_prim (fst.comp snd) (fst.comp (snd.comp snd)))
      (snd.comp (snd.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))
  refine (Primrec.list_rec Primrec.id (const []) h).of_eq ?_
  intro l
  change List.recOn (motive := fun _ => List ℕ) l []
    (fun i t r => if i ∈ t then r else i :: r) = l.dedup
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.dedup_cons]; exact congrArg (fun z => if i ∈ l then z else i :: z) ih

private theorem strip_prim : Primrec stripEmpty := by
  let step (_ : Terms) (p : List ℕ × Terms) :=
    if p.1 = [] then p.2 else p.1 :: p.2
  have h : Primrec₂ step := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (fst.comp snd) (const []))
      (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd))
  refine (Primrec.list_foldr Primrec.id (const []) h).of_eq ?_
  intro l
  change l.foldr (fun t r => if t = [] then r else t :: r) [] = stripEmpty l
  unfold stripEmpty
  induction l with
  | nil => rfl
  | cons s l ih => by_cases h : s = [] <;> simp [ih,h]

private theorem scaled_prim (n : ℕ) : Primrec₂ (scaledTerms n) := by
  have h : Primrec (fun p : Terms => List.replicate n p) := by
    induction n with
    | zero => exact const []
    | succ n ih => exact (list_cons.comp Primrec.id ih).of_eq fun p => (List.replicate_succ).symm
  exact Primrec₂.mk (list_append.comp (list_flatten.comp (h.comp fst)) snd)

theorem output_prim : Primrec₂ output := by
  have hp : Primrec (fun l : Rows => l.flatMap rowPlus) :=
    list_flatMap Primrec.id (Primrec₂.mk (rowPlus_prim.comp snd))
  have hn : Primrec (fun l : Rows => l.flatMap rowMinus) :=
    list_flatMap Primrec.id (Primrec₂.mk (rowMinus_prim.comp snd))
  have hq : Primrec₂ package := by
    apply Primrec₂.mk
    exact (dedup_prim.comp (list_cons.comp (const 0)
      (list_flatten.comp (list_append.comp fst snd)))).pair (Primrec.pair fst snd)
  apply Primrec₂.mk
  exact hq.comp (strip_prim.comp ((scaled_prim 288).comp (hp.comp fst) (hn.comp snd)))
    (strip_prim.comp ((scaled_prim 288).comp (hn.comp fst) (hp.comp snd)))

private theorem rowPlus_read (t : Row) :
    (rowPlus t).map List.toFinset = Compiler.positive (readRow t) := by
  rcases t with ⟨a,b,x,y,z⟩
  cases a <;> cases b <;>
    simp [rowPlus,readRow,Compiler.positive,List.toFinset_append]
  ext i
  simp

private theorem rowMinus_read (t : Row) :
    (rowMinus t).map List.toFinset = Compiler.negative (readRow t) := by
  rcases t with ⟨a,b,x,y,z⟩
  cases a <;> cases b <;>
    simp [rowMinus,readRow,Compiler.negative,List.toFinset_append] <;> ext i <;> simp

variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (v : ℕ → Obs Ω)

private theorem strip_part (l : Terms) :
    part μ.H v ((stripEmpty l).map List.toFinset) = part μ.H v (l.map List.toFinset) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    by_cases h : s = []
    · subst s
      simpa [part,stripEmpty] using ih
    · rw [show stripEmpty (s::l) = s :: stripEmpty l from
        List.filter_cons_of_pos (decide_eq_true h)]
      simpa [part] using congrArg (fun z => μ.H (s.toFinset.sup v) + z) ih

private theorem generic_score (n : ℕ) (l r : Rows) :
    score μ v
      ((stripEmpty (scaledTerms n (l.flatMap rowPlus) (r.flatMap rowMinus))).map List.toFinset)
      ((stripEmpty (scaledTerms n (l.flatMap rowMinus) (r.flatMap rowPlus))).map List.toFinset) =
      (n:ℝ) * Compiler.total μ.H v (l.map readRow) - Compiler.total μ.H v (r.map readRow) := by
  unfold score linval
  rw [strip_part,strip_part,← Compiler.expand_sub]
  simp only [scaledTerms,Compiler.repeatTerms,linval,List.map_append,List.map_flatten,
    List.map_replicate,List.map_flatMap,List.flatMap_map,rowPlus_read,rowMinus_read]

theorem output_score (l r : Rows) :
    score μ v ((output l r).2.1.map List.toFinset) ((output l r).2.2.map List.toFinset) =
      288 * Compiler.total μ.H v (l.map readRow) - Compiler.total μ.H v (r.map readRow) := by
  simpa only [Nat.cast_ofNat] using generic_score μ v 288 l r

end Amplify.Raw
