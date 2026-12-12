import Amplify.GraphMatch

/-! Every finite table with natural weights is represented exactly, including
repeated entries. A separate path is used for each copy of each row. -/
noncomputable section
namespace Amplify.Graph.Spine
open Classical Anchor
variable {X A D B : Type} {k : ℕ}

namespace Diagram
variable (d : Diagram k D B)

def take (b : B) : d.Matches (d.lab b) (d.inp b) := by
  refine ⟨fun i => .inr (b,i),fun _ => rfl,?_,?_⟩
  · intro i j h
    exact ⟨rfl,(inner_map incl _ _ _ _).mp h⟩
  · intro i z h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨i,rfl,hy⟩

end Diagram

variable (w : Table k D)

abbrev Record := Σ t : Fin k, Σ v : Fin k → Option D, Fin (w t v)

def encode : Diagram k D (Record w) := ⟨fun r => r.1,fun r => r.2.1⟩

def copy (t : Fin k) (v : Fin k → Option D) (n : Fin (w t v)) : (encode w).Matches t v :=
  (encode w).take ⟨t,v,n⟩

theorem copy_bij (t : Fin k) (v : Fin k → Option D) :
    Function.Bijective (copy w t v) := by
  constructor
  · intro i j h
    have e : (Sum.inr (⟨t,v,i⟩, Sum.inr 0) : Carrier k D (Record w)) =
        Sum.inr (⟨t,v,j⟩, Sum.inr 0) :=
      congrArg (fun f => f.val (.inr 0)) h
    simpa using e
  · intro f
    obtain ⟨⟨s,r,n⟩,h⟩ := (encode w).stick t v f
    obtain ⟨a,b⟩ := (encode w).recover t v f h
    change s = t at a
    change r = v at b
    subst s r
    exact ⟨n,Subtype.ext (funext fun i => (h i).symm)⟩

theorem decode_encode (t : Fin k) (v : Fin k → Option D) :
    decode (encode w).raw.toSimple Diagram.colors k t (row Diagram.incl v) = w t v :=
  (Nat.card_congr (Equiv.ofBijective _ (copy_bij w t v)).symm).trans (Nat.card_fin _)

private theorem typed_listed {U V : Type} [Fintype U] [Fintype V] (g : Raw U) (d : Raw V)
    (L : Tag → V → Prop) (e : ∀ t z, L t z ↔ t = d.col z) :
    typed g d = listed g d.toSimple L := by
  rw [show L = (fun t z => t = d.col z) by exact funext fun t => funext fun z => propext (e t z)]
  have aux (T : Type) (i j : Fintype T) : @Fintype.card T i = @Fintype.card T j :=
    congrArg (fun z => @Fintype.card T z) (Subsingleton.elim i j)
  unfold typed listed
  exact aux _ _ _

set_option maxHeartbeats 600000 in
theorem typed_eval [Fintype X] [Fintype A] [Fintype D] (q : Diagram k X A) :
    typed q.raw (encode w).raw = q.eval w := by
  rw [typed_listed _ _ Diagram.colors (fun _ _ => Iff.rfl)]
  rw [Diagram.list_eval]
  symm
  unfold Diagram.eval
  let e := Diagram.incl (D:=D) (k:=k) (B:=Record w)
  apply Fintype.sum_equiv ((Equiv.refl X).arrowCongr e)
  intro x
  apply Finset.prod_congr rfl
  intro a _
  have h : row (((Equiv.refl X).arrowCongr e) x) (q.inp a) =
      row e (row x (q.inp a)) := by
    funext i
    simp only [row,Option.map_map]
    rfl
  rw [h]
  exact (decode_encode w _ _).symm

end Amplify.Graph.Spine
