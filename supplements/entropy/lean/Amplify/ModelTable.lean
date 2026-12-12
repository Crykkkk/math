import Amplify.ModelInput
import Amplify.ModelInterface

/-!
Primitive recursive presentation of the two-stack program associated to a
fixed finite TM0 program and a variable finite input. The fixed states are
numbered first. Loading states receive consecutive numbers above them.
-/
noncomputable section
namespace Amplify
open Turing
namespace Post.Table
open RecBridge
variable {Γ Λ : Type} [Fintype Γ] [Fintype Λ]

abbrev Fixed (Γ Λ : Type) := Bool × Λ × Γ
abbrev width (Γ Λ : Type) [Fintype Γ] [Fintype Λ] := Fintype.card (Fixed Γ Λ)

def index (z : Fixed Γ Λ) := (Fintype.equivFin (Fixed Γ Λ) z).val

theorem index_lt (z : Fixed Γ Λ) : index z < width Γ Λ :=
  (Fintype.equivFin _ z).isLt

theorem index_injective : Function.Injective (index (Γ := Γ) (Λ := Λ)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

def number {n : ℕ} : State Γ Λ n → ℕ
  | .normal q b => index (false,q,b)
  | .back q b => index (true,q,b)
  | .load k => width Γ Λ + k.val

theorem number_injective {n : ℕ} : Function.Injective (number (Γ := Γ) (Λ := Λ) (n := n)) := by
  intro x y e
  cases x with
  | normal q b =>
    have lo := index_lt (false,q,b)
    cases y with
    | normal q' b' => simpa using index_injective e
    | back q' b' => have := index_injective e; simp at this
    | load k => simp only [number] at e; omega
  | back q b =>
    have lo := index_lt (true,q,b)
    cases y with
    | normal q' b' => have := index_injective e; simp at this
    | back q' b' => simpa using index_injective e
    | load k => simp only [number] at e; omega
  | load k =>
    cases y with
    | normal q' b' => have := index_lt (false,q',b'); simp only [number] at e; omega
    | back q' b' => have := index_lt (true,q',b'); simp only [number] at e; omega
    | load k' =>
      have eq : k.val = k'.val := Nat.add_left_cancel e
      rw [Fin.ext eq]

def encodeQ (Λ : Type) [Fintype Λ] (w : List Γ) : Control Γ Λ w ↪ ℕ :=
  ⟨number, number_injective⟩

def qs (Λ : Type) [Fintype Λ] (w : List Γ) := List.range (width Γ Λ + w.tail.length)

theorem qs_spec (w : List Γ) (n : ℕ) :
    n ∈ qs Λ w ↔ ∃ q, encodeQ Λ w q = n := by
  rw [qs, List.mem_range]
  constructor
  · intro h
    by_cases small : n < width Γ Λ
    · obtain ⟨⟨tag,q,b⟩,e⟩ := (Fintype.equivFin (Fixed Γ Λ)).surjective ⟨n,small⟩
      cases tag
      · exact ⟨.normal q b,congrArg Fin.val e⟩
      · exact ⟨.back q b,congrArg Fin.val e⟩
    · have diff : n-width Γ Λ < w.tail.length := by omega
      exact ⟨.load ⟨_,diff⟩, Nat.add_sub_of_le (Nat.le_of_not_lt small)⟩
  · rintro ⟨q,rfl⟩
    cases q with
    | normal q b =>
      exact Nat.lt_of_lt_of_le (index_lt (false,q,b)) (Nat.le_add_right _ _)
    | back q b =>
      exact Nat.lt_of_lt_of_le (index_lt (true,q,b)) (Nat.le_add_right _ _)
    | load k => exact Nat.add_lt_add_left k.isLt _

variable [Primcodable Γ]

def encodeA (Γ : Type) [Primcodable Γ] : Γ ↪ ℕ :=
  ⟨Encodable.encode, Encodable.encode_injective⟩

def alph (Γ : Type) [Fintype Γ] [Primcodable Γ] : List ℕ :=
  (Finset.univ : Finset Γ).toList.map (encodeA Γ)

theorem alph_spec (n : ℕ) : n ∈ alph Γ ↔ ∃ b, encodeA Γ b = n := by
  simp [alph]

theorem alph_nodup : (alph Γ).Nodup :=
  (Finset.nodup_toList _).map (encodeA Γ).injective

theorem qs_prim : Primrec (qs (Γ := Γ) Λ) :=
  Primrec.list_range.comp
    (Primrec.nat_add.comp (Primrec.const _) (Primrec.list_length.comp Primrec.list_tail))

variable [Inhabited Γ] [Inhabited Λ]

def loadCode (Λ : Type) [Fintype Λ] [Inhabited Λ] (w : List Γ) (k : ℕ) : ℕ :=
  if k = 0 then index (false,(default : Λ),w.headI) else width Γ Λ + k.pred

omit [Primcodable Γ] in
theorem load_eq (w : List Γ) (k : ℕ) (h : k ≤ w.tail.length) :
    loadCode Λ w k = encodeQ Λ w (boot w k h) := by
  cases k <;> rfl

theorem load_prim : Primrec₂ (loadCode (Γ := Γ) Λ) := by
  have hi := finite_primrec (fun x : Γ => index (false,(default : Λ),x))
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (hi.comp (Primrec.list_headI.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.const _) (Primrec.pred.comp Primrec.snd))

def initial (Λ : Type) [Fintype Λ] [Inhabited Λ] (w : List Γ) :=
  loadCode Λ w w.tail.length

theorem init_prim : Primrec (initial (Γ := Γ) Λ) :=
  load_prim.comp Primrec.id (Primrec.list_length.comp Primrec.list_tail)

def unletter (n : Option ℕ) : Option Γ := n.bind Encodable.decode

omit [Fintype Γ] [Inhabited Γ] in
@[simp] theorem unletter_map (x : Option Γ) : unletter (x.map (encodeA Γ)) = x := by
  cases x <;> simp [unletter,encodeA,Encodable.encodek]

omit [Fintype Γ] [Inhabited Γ] in
theorem unletter_prim : Primrec (unletter (Γ := Γ)) :=
  Primrec.option_bind Primrec.id (Primrec₂.mk (Primrec.decode.comp Primrec.snd))

def slot (Γ Λ : Type) [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ]
    (n : ℕ) : Fin (width Γ Λ) :=
  ⟨n % width Γ Λ, Nat.mod_lt _ Fintype.card_pos⟩

omit [Primcodable Γ] in
theorem slot_prim : Primrec (slot Γ Λ) :=
  Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const _))

omit [Primcodable Γ] in
theorem slot_index (z : Fixed Γ Λ) :
    (Fintype.equivFin (Fixed Γ Λ)).symm (slot Γ Λ (index z)) = z := by
  have eq : slot Γ Λ (index z) = Fintype.equivFin _ z :=
    Fin.ext (Nat.mod_eq_of_lt (index_lt z))
  rw [eq, Equiv.symm_apply_apply]

def table (P : TM0.Machine Γ Λ)
    (x : Fin (width Γ Λ) × Option Γ × Option Γ) : StepOut :=
  let z := (Fintype.equivFin (Fixed Γ Λ)).symm x.1
  let q := z.2.1
  let b := z.2.2
  let l := x.2.1.getD default
  let r := x.2.2.getD default
  if z.1 then
    some (index (false,q,l), false, encodeA Γ b)
  else
    match P q b with
    | none => none
    | some (q', .move .left) => some (index (false,q',l), false, encodeA Γ b)
    | some (q', .move .right) => some (index (false,q',r), true, encodeA Γ b)
    | some (q', .write a) => some (index (true,q',r), true, encodeA Γ a)

def step (P : TM0.Machine Γ Λ) (x : StepIn (List Γ)) : StepOut :=
  let w := x.1
  let n := x.2.1
  if n < width Γ Λ then
    table P (slot Γ Λ n, unletter x.2.2.1, unletter x.2.2.2)
  else
    let k := n - width Γ Λ
    some (loadCode Λ w k, false, encodeA Γ (w.tail.getD k default))

theorem step_prim (P : TM0.Machine Γ Λ) : Primrec (step P) := by
  have hn : Primrec (fun x : StepIn (List Γ) => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun x : StepIn (List Γ) => x.2.2) := Primrec.snd.comp Primrec.snd
  have hk := Primrec.nat_sub.comp hn (Primrec.const (width Γ Λ))
  have act := finite_primrec (table P)
  apply Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const (width Γ Λ)))
  · exact act.comp ((slot_prim.comp hn).pair
      ((unletter_prim.comp (Primrec.fst.comp ht)).pair
       (unletter_prim.comp (Primrec.snd.comp ht))))
  · exact Primrec.option_some.comp ((load_prim.comp Primrec.fst hk).pair
      ((Primrec.const false).pair
       (Primrec.encode.comp ((Primrec.list_getD (default : Γ)).comp
        (Primrec.list_tail.comp Primrec.fst) hk))))

theorem step_eq (P : TM0.Machine Γ Λ) (w : List Γ) (q : Control Γ Λ w)
    (tops : Bool → Option Γ) :
    step P (w, encodeQ Λ w q, (tops false).map (encodeA Γ), (tops true).map (encodeA Γ)) =
      ((modelTM0 P w).step q tops).map (fun a => (encodeQ Λ w a.q, a.s, encodeA Γ a.b)) := by
  change step P (w, number q, _, _) =
    (instr P w q tops).map (fun a => (number a.q, a.s, encodeA Γ a.b))
  cases q with
  | normal q x =>
    simp only [step,number, if_pos (index_lt (false,q,x)), unletter_map,
      table, slot_index, Bool.false_eq_true, if_false, instr]
    cases e : P q x with
    | none => rfl
    | some pair =>
      rcases pair with ⟨q',stmt⟩
      cases stmt with
      | move d => cases d <;> rfl
      | write => rfl
  | back q x =>
    simp only [step,number, if_pos (index_lt (true,q,x)), unletter_map,
      table, slot_index, if_true, instr]
    rfl
  | load k =>
    have big : ¬ width Γ Λ + k.val < width Γ Λ := by omega
    simp only [step,number, if_neg big,Nat.add_sub_cancel_left, instr, Option.map_some]
    rw [List.getD_eq_getElem _ _ k.isLt, load_eq _ _ k.isLt.le]
    rfl

end Post.Table

open Post.Table

def postPresentation {Γ Λ : Type} [Fintype Γ] [Primcodable Γ] [Inhabited Γ]
    [Fintype Λ] [Inhabited Λ] (P : TM0.Machine Γ Λ) : MachinePresentation (modelTM0 P) where
  encodeQ := encodeQ Λ
  encodeA := encodeA Γ
  qs := qs Λ
  alph := alph Γ
  init := initial Λ
  step := step P
  qs_prim := qs_prim
  init_prim := init_prim
  step_prim := step_prim P
  qs_nodup _ := List.nodup_range
  alph_nodup := alph_nodup
  qs_spec := qs_spec
  alph_spec := alph_spec
  init_spec w := load_eq w w.tail.length le_rfl
  step_spec := step_eq P

end Amplify
