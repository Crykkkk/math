import Amplify.Entropy
import Amplify.Score

/-!
The two queries in factored evaluation form. The schema consists of one full
relation and a relation on each positive subset. Unused symbols are immaterial.
Multiplicity arithmetic is in the natural numbers throughout.
-/

noncomputable section
namespace Amplify.CQ
open Classical

variable {ι D X Y : Type}

def proj (S : Finset ι) (x : ι → D) : S → D := fun i => x i

def coord (D : Type) (i : ι) : Obs (ι → D) := Obs.read fun x => x i

theorem rel_fin_sup (S : Finset ι) (v : ι → Obs X) (x y : X) :
    Obs.rel (S.sup v) x y ↔ ∀ i ∈ S, Obs.rel (v i) x y := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [Finset.sup_insert, ih]

theorem obs_proj (D : Type) (S : Finset ι) :
    Obs.read (proj S : (ι → D) → (S → D)) = S.sup (coord D) := by
  apply Obs.ext
  intro x y
  rw [rel_fin_sup, Obs.rel_read]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,
    fun h => funext fun i => h i i.property⟩

structure DB (ι D : Type) where
  R : (ι → D) → ℕ
  U : (S : Finset ι) → (S → D) → ℕ

def IsSet (db : DB ι D) : Prop :=
  (∀ x, db.R x ≤ 1) ∧ ∀ S u, db.U S u ≤ 1

def count [Fintype X] (w : X → ℕ) : ℕ := ∑ x, w x

def margin [Fintype X] (p : X → Y) (w : X → ℕ) (y : Y) : ℕ :=
  ∑ x, if p x = y then w x else 0

variable (db : DB ι D)

def block (P : List (Finset ι)) (x : ι → D) : ℕ :=
  db.R x * (P.map fun S => db.U S (proj S x)).prod

@[simp] theorem block_nil : block db [] = db.R := by
  funext x
  simp [block]

theorem block_cons (S : Finset ι) (P : List (Finset ι)) (x : ι → D) :
    block db (S :: P) x = db.U S (proj S x) * block db P x := by
  simp [block, mul_left_comm]

variable [Fintype ι] [Fintype D]

def star (N : List (Finset ι)) (x : ι → D) : ℕ :=
  db.R x * (N.map fun S => margin (proj S) db.R (proj S x)).prod

@[simp] theorem star_nil : star db [] = db.R := by
  funext x
  simp [star]

theorem star_cons (S : Finset ι) (N : List (Finset ι)) (x : ι → D) :
    star db (S :: N) x = margin (proj S) db.R (proj S x) * star db N x := by
  simp [star, mul_left_comm]

def leaves (k : ℕ) (P : List (Finset ι)) : ℕ :=
  (P.map fun S => count fun u => (db.U S u)^k).prod

omit [Fintype ι] in
@[simp] theorem leaves_nil (k : ℕ) : leaves db k [] = 1 := by
  simp [leaves]

omit [Fintype ι] in
theorem leaves_cons (k : ℕ) (S : Finset ι) (P : List (Finset ι)) :
    leaves db k (S :: P) = (count fun u => (db.U S u)^k) * leaves db k P := rfl

def valA (P N : List (Finset ι)) : ℕ := (count (block db P))^(N.length+1)

def valB (P N : List (Finset ι)) : ℕ := count (star db N) * leaves db (N.length+1) P

def BagHolds (P N : List (Finset ι)) : Prop :=
  ∀ {D : Type} [Fintype D] (d : DB ι D), valA d P N ≤ valB d P N

def SetHolds (P N : List (Finset ι)) : Prop :=
  ∀ {D : Type} [Fintype D] (d : DB ι D), IsSet d → valA d P N ≤ valB d P N

theorem set_of_bag (P N : List (Finset ι)) (h : BagHolds P N) : SetHolds P N :=
  fun d _ => h d

end Amplify.CQ
