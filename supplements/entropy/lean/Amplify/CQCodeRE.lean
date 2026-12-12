import Amplify.CQCodeVerifier
import Amplify.CQCodeAssign

/-! Exact semidecision of noncontainment for arbitrary pairs of finite
Boolean conjunctive query codes. Even malformed words have the evaluation
defined by `Code.eval`. No syntactic restriction enters the search. -/

noncomputable section
namespace Amplify.CQ.Code
open Classical

variable {D : Type} {n : ℕ}

def tupleCode (e : D ≃ Fin n) (p : ℕ × List D) : AtomWord :=
  (p.1,p.2.map (fun x => (e x).val))

private theorem map_inj {X Y : Type} {f : X → Y} (h : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l
  induction l with
  | nil => intro r he; cases r <;> simp_all
  | cons x l ih =>
    intro r he
    cases r with
    | nil => simp at he
    | cons y r =>
      obtain ⟨hxy,hlr⟩ := List.cons.inj he
      rw [h hxy, ih hlr]

theorem tupleCode_inj (e : D ≃ Fin n) : Function.Injective (tupleCode e) := by
  rintro ⟨r,l⟩ ⟨s,m⟩ he
  have h : Function.Injective fun x => (e x).val :=
    fun _ _ hx => e.injective (Fin.ext hx)
  obtain ⟨hr,hl⟩ := Prod.mk.inj he
  exact Prod.ext hr (map_inj h hl)

private theorem read_nonzero_mem (t : Table) (k : AtomWord) (h : readTable t k ≠ 0) :
    k ∈ t.map Prod.fst := by
  unfold readTable at h
  induction t with
  | nil => exact False.elim (h rfl)
  | cons a t ih =>
    rw [List.map_cons,List.mem_cons]
    by_cases he : a.1 = k
    · exact .inl he.symm
    · exact .inr (ih (by simpa [he] using h))

def asData (b : Bool) (c : Certificate) : Data (Fin c.1) where
  weight r l := limit b (readTable c.2 (r,l.map Fin.val))
  finite := by
    let e := Equiv.refl (Fin c.1)
    refine ((List.finite_toSet (c.2.map Prod.fst)).preimage (tupleCode_inj e).injOn).subset ?_
    rintro ⟨r,l⟩ h
    change limit b (readTable c.2 (r,l.map Fin.val)) ≠ 0 at h
    apply read_nonzero_mem c.2 (r,l.map Fin.val)
    intro hz
    exact h (by simp [hz,limit])

theorem asData_set (c : Certificate) : IsSet (asData true c) := by
  intro r l
  exact min_le_right _ _

theorem asData_eval (b : Bool) (c : Certificate) (q : Word) :
    valueCode b c q = eval (asData b c) q :=
  valueCode_eq (asData b c) (Equiv.refl _) b c.2 (fun _ _ => rfl) q

def save (d : Data D) (e : D ≃ Fin n) : Table :=
  d.finite.toFinset.toList.map fun p => (tupleCode e p,d.weight p.1 p.2)

theorem save_read (d : Data D) (e : D ≃ Fin n) (p : ℕ × List D) :
    readTable (save d e) (tupleCode e p) = d.weight p.1 p.2 := by
  unfold save
  rw [readTable_map _ _ (fun q => d.weight q.1 q.2) (tupleCode_inj e) p]
  by_cases h : d.weight p.1 p.2 = 0
  · simp [h]
  · have hm : p ∈ d.finite.toFinset.toList :=
      Finset.mem_toList.mpr (Set.Finite.mem_toFinset _ |>.mpr h)
    rw [if_pos hm]

variable [Fintype D]

def certificate (d : Data D) : Certificate :=
  (Fintype.card D,save d (Fintype.equivFin D))

theorem certificate_eval (d : Data D) (b : Bool) (h : b = true → IsSet d) (q : Word) :
    valueCode b (certificate d) q = eval d q := by
  refine valueCode_eq d (Fintype.equivFin D) b _ ?_ q
  intro r l
  change limit b (readTable (save d (Fintype.equivFin D)) (tupleCode (Fintype.equivFin D) (r,l))) =
    d.weight r l
  rw [save_read]
  cases b with
  | false => rfl
  | true => exact min_eq_left (h rfl r l)

theorem not_bag_re : REPred (fun w : Instance => ¬ BagLe w) := by
  apply (witness_re false).of_eq
  intro w
  constructor
  · rintro ⟨c,hc⟩ h
    rw [asData_eval,asData_eval] at hc
    exact (h (asData false c)).not_gt hc
  · intro h
    by_contra hn
    apply h
    intro D _ d
    by_contra! ht
    apply hn
    have he : false = true → IsSet d := by simp
    exact ⟨certificate d, by rwa [certificate_eval d false he,certificate_eval d false he]⟩

theorem not_set_re : REPred (fun w : Instance => ¬ SetLe w) := by
  apply (witness_re true).of_eq
  intro w
  constructor
  · rintro ⟨c,hc⟩ h
    rw [asData_eval,asData_eval] at hc
    exact (h (asData true c) (asData_set c)).not_gt hc
  · intro h
    by_contra hn
    apply h
    intro D _ d hd
    by_contra! ht
    apply hn
    have he : true = true → IsSet d := fun _ => hd
    exact ⟨certificate d, by rwa [certificate_eval d true he,certificate_eval d true he]⟩

end Amplify.CQ.Code
