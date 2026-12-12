import Amplify.UTPulse
import Amplify.UCUniversal

/-! Effective universal bad-prefix tree. A finite witness specifies
two positions, a payload prefix and suffix, and a time bound. -/
noncomputable section
namespace Amplify.U.Stream
open Nat.Partrec (Code)
open Select Select.Cert
variable {d : ℕ}

def denied (d : ℕ) (i : ℕ) (w : List (Fin d → Bool)) : Prop :=
  ((program i).eval (serial w)).Dom

def universalBad (d : ℕ) : Tags (Fin d) → Prop := exclude (denied d)

private abbrev Witness (d : ℕ) := ℕ × ℕ × List (Fin d → Bool) × List (Fin d → Bool) × ℕ
private def verify (x : Tags (Fin d) × Witness d) : Prop :=
  wrong x.1 x.2.1 x.2.2.1 ∨ (hit x.1 none x.2.1 ∧
    payload x.1 = x.2.2.2.1 ++ x.2.2.2.2.1 ∧
    Code.evaln x.2.2.2.2.2 (program x.2.1) (serial x.2.2.2.1) ≠ none)

section
variable {A : Type} [Primcodable A]
    {w : A → Tags (Fin d)} {i q : A → ℕ}

theorem hit_pr (j : Slots (Fin d)) (hw : Primrec w) (hi : Primrec i) :
    PrimrecPred (fun x => hit (w x) j (i x)) := by
  have f : Primrec (fun b : Letter (Fin d) => b j) := RecBridge.finite_primrec _
  have m : Primrec (fun x => (w x).map fun b => b j) :=
    Primrec.list_map hw (Primrec₂.mk (f.comp Primrec.snd))
  exact Primrec.eq.comp (Primrec.list_getElem?.comp m hi) (Primrec.const (some true))

theorem wrong_pr (hw : Primrec w) (hi : Primrec i) (hq : Primrec q) :
    PrimrecPred (fun x => wrong (w x) (i x) (q x)) := by
  have hs : Primrec (fun x => 2*i x+1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hi)
  have hd : Primrec (fun x => q x/2) := Primrec.nat_div.comp hq (Primrec.const 2)
  have ht : Primrec (fun x => 2*(q x/2)+1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hd)
  exact ((hit_pr none hw hi).and ((hit_pr none hw hq).and (Primrec.eq.comp hi hq).not)).or
    (((hit_pr none hw hi).and ((Primrec.nat_lt.comp hs (Primrec.list_length.comp hw)).and
      (hit_pr (some none) hw hs).not)).or
    ((hit_pr (some none) hw hq).and
      ((Primrec.eq.comp hq ht).not.or (hit_pr none hw hd).not)))

theorem payload_pr (hw : Primrec w) : Primrec (fun x => payload (w x)) := by
  have f : Primrec (fun b : Letter (Fin d) => fun j => b (some (some j))) :=
    RecBridge.finite_primrec _
  exact Primrec.list_map hw (Primrec₂.mk (f.comp Primrec.snd))
end

private theorem verify_pr (d : ℕ) : PrimrecPred (verify (d:=d)) := by
  let A := Tags (Fin d) × Witness d
  have hi : Primrec fun x : A => x.2.1 := Primrec.fst.comp Primrec.snd
  have hq : Primrec fun x : A => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pair : Primrec fun x : A => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hu := Primrec.fst.comp pair
  have ht := Primrec.fst.comp (Primrec.snd.comp pair)
  have hk := Primrec.snd.comp (Primrec.snd.comp pair)
  exact (wrong_pr Primrec.fst hi hq).or ((hit_pr none Primrec.fst hi).and
    ((Primrec.eq.comp (payload_pr Primrec.fst) (Primrec.list_append.comp hu ht)).and
      (Primrec.eq.comp (Code.primrec_evaln.comp
        ((hk.pair ((Primrec.ofNat Code).comp hi)).pair (Primrec.encode.comp hu)))
        (Primrec.const none)).not))

theorem universal_re (d : ℕ) : REPred (universalBad d) := by
  refine (exists_re (verify_pr d)).of_eq ?_
  intro w
  constructor
  · rintro ⟨⟨i,q,u,t,k⟩,bad|⟨hi,e,b⟩⟩
    · exact Or.inl ⟨i,q,bad⟩
    · change Code.evaln k (program i) (serial u) ≠ none at b
      refine Or.inr ⟨i,u,t,hi,e,?_⟩
      cases p : Code.evaln k (program i) (serial u) with
      | none => exact False.elim (b p)
      | some y => exact Part.dom_iff_mem.mpr ⟨y,Code.evaln_sound p⟩
  · rintro (⟨i,q,h⟩|⟨i,u,t,hi,e,p⟩)
    · exact ⟨(i,q,[],[],0),Or.inl h⟩
    · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp p
      obtain ⟨k,hk⟩ := Code.evaln_complete.mp hy
      refine ⟨(i,0,u,t,k),Or.inr ⟨hi,e,?_⟩⟩
      change Code.evaln k (program i) (serial u) ≠ none
      rw [Option.mem_def.mp hk]
      simp

theorem denied_index (D : List (Fin d → Bool) → Prop) (h : REPred D) : ∃ i, denied d i = D := by
  obtain ⟨i,h⟩ := indexAux D h
  exact ⟨i,funext fun x => propext (h x)⟩

end Amplify.U.Stream
