import Amplify.UTSection

/-! Finite enumeration of a prefix chain and of a whole level, with
primitive recursive certificates for both procedures. -/
noncomputable section
namespace Amplify.U.Stream.BoxTest
open Classical
variable {A : Type}

def initial (w : List A) : List (List A) :=
  List.recOn w [[]] (fun a _ v => [] :: v.map (List.cons a))

theorem mem_initial {u w : List A} : u ∈ initial w ↔ u <+: w := by
  induction w generalizing u with
  | nil => simp [initial]
  | cons b w ih =>
    change u ∈ ([] :: (initial w).map (List.cons b)) ↔ _
    rw [List.mem_cons,List.mem_map,List.prefix_cons_iff]
    constructor
    · rintro (rfl|⟨t,ht,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨t,rfl,(ih (u:=t)).mp ht⟩
    · rintro (rfl|⟨t,rfl,ht⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨t,(ih (u:=t)).mpr ht,rfl⟩

theorem initial_pr (A : Type) [Primcodable A] : Primrec (initial (A:=A)) := by
  let step := fun (_ : List A) (v : A × List A × List (List A)) =>
    [] :: v.2.2.map (List.cons v.1)
  have p : Primrec₂ step := by
    apply Primrec₂.mk
    have l : Primrec fun x : List A × A × List A × List (List A) => x.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have b : Primrec fun x : List A × A × List A × List (List A) => x.2.1 :=
      Primrec.fst.comp Primrec.snd
    exact Primrec.list_cons.comp (Primrec.const []) (Primrec.list_map l
      (Primrec₂.mk (Primrec.list_cons.comp (b.comp Primrec.fst) Primrec.snd)))
  exact Primrec.list_rec Primrec.id (Primrec.const [[]]) p

def level (A : Type) [Fintype A] : ℕ → List (List A) :=
  Nat.rec [[]] (fun _ v => v.flatMap fun w => (Finset.univ : Finset A).toList.map fun b => b::w)

theorem mem_level [Fintype A] {w : List A} {n : ℕ} : w ∈ level A n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [level]
  | succ n ih =>
    change w ∈ (level A n).flatMap (fun v => (Finset.univ : Finset A).toList.map fun b => b::v) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,h⟩
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      simp [ih.mp hu]
    · cases w with
      | nil => simp
      | cons b w =>
        intro h
        exact ⟨w,ih.mpr (by simpa using h),List.mem_map.mpr ⟨b,by simp,rfl⟩⟩

theorem level_pr (A : Type) [Primcodable A] [Fintype A] : Primrec (level A) := by
  let step := fun (_ : ℕ) (v : List (List A)) =>
    v.flatMap fun w => (Finset.univ : Finset A).toList.map fun b => b::w
  have p : Primrec₂ step := by
    apply Primrec₂.mk
    apply Primrec.list_flatMap Primrec.snd
    apply Primrec₂.mk
    exact Primrec.list_map (Primrec.const (Finset.univ : Finset A).toList)
      (Primrec₂.mk (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  exact Primrec.nat_rec₁ [[]] p

end Amplify.U.Stream.BoxTest
