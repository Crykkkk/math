import Amplify.UCRing
import Amplify.UTCert

/-!
Finite rank certificates carried by a fixed primitive-recursive data type.
The dimensions vary with the certificate. Ragged matrix tables are read
with a default value, and only their indicated rectangles are used.
-/
noncomputable section
namespace Amplify.U.RankCE
open Classical Finset Restrict

variable {A K R : Type} [Primcodable A] [Inhabited A] [CommRing R]

abbrev Table (A : Type) := List (List A)

def atEntry (t : Table A) (i j : ℕ) : A := ((t[i]?.getD [])[j]?).getD default

def store (C : RingCode A R) {m n : ℕ} (v : Fin m → Fin n → R) : Table A :=
  List.ofFn fun i => List.ofFn fun j => Function.surjInv C.onto (v i j)

theorem at_store (C : RingCode A R) {m n : ℕ} (v : Fin m → Fin n → R)
    (i : Fin m) (j : Fin n) : C.val (atEntry (store C v) i j) = v i j := by
  simp [atEntry,store,i.isLt,j.isLt,Function.surjInv_eq]

def make (d : Finset K → ℕ) (n : ℕ)
    (u w : Finset K → ℕ → ℕ → R) (a b : Finset K → K → ℕ → ℕ → R) :
    Cert K d n R where
  u s j z := u s j z
  w s z l := w s z l
  a s i j l := a s i j l
  b s i j l := b s i j l

def Checks (d : Finset K → ℕ) (n : ℕ)
    (u w : Finset K → ℕ → ℕ → R) (a b : Finset K → K → ℕ → ℕ → R) : Prop :=
  (∀ s, ∀ j < d s, ∀ l < d s,
    (∑ z ∈ range n, u s j z * w s z l) = if j = l then 1 else 0) ∧
  (∀ s, ∀ i ∈ s, ∀ j < d {i}, ∀ z < n,
    u {i} j z = ∑ l ∈ range (d s), a s i j l * u s l z) ∧
  (∀ s, ∀ j < d s, ∀ z < n,
    u s j z = ∑ i ∈ s, ∑ l ∈ range (d {i}), b s i j l * u {i} l z)

theorem make_valid (d : Finset K → ℕ) (n : ℕ)
    (u w : Finset K → ℕ → ℕ → R) (a b : Finset K → K → ℕ → ℕ → R) :
    (make d n u w a b).Valid ↔ Checks d n u w a b := by
  simp only [Cert.Valid,make,Checks,Fin.forall_iff,Fin.mk.injEq]
  have e₁ (s : Finset K) (j l : ℕ) :
      (∑ z : Fin n, u s j z * w s z l) = ∑ z ∈ range n, u s j z * w s z l :=
    Fin.sum_univ_eq_sum_range (fun z => u s j z * w s z l) n
  have e₂ (s : Finset K) (i : K) (j z : ℕ) :
      (∑ l : Fin (d s), a s i j l * u s l z) = ∑ l ∈ range (d s), a s i j l * u s l z :=
    Fin.sum_univ_eq_sum_range (fun l => a s i j l * u s l z) _
  have e₃ (s : Finset K) (i : K) (j z : ℕ) :
      (∑ l : Fin (d {i}), b s i j l * u {i} l z) =
        ∑ l ∈ range (d {i}), b s i j l * u {i} l z :=
    Fin.sum_univ_eq_sum_range (fun l => b s i j l * u {i} l z) _
  simp only [e₁,e₂,e₃]

abbrev Idx (K : Type) [Fintype K] := Fin (Fintype.card K)
abbrev Local (K A : Type) [Fintype K] := Table A × Table A × (Idx K → Table A × Table A)
abbrev Data (K A : Type) [Fintype K] :=
  ℕ × (Idx (Finset K) → ℕ) × (Idx (Finset K) → Local K A)

variable [Fintype K]

def dim (p : Data K A) (s : Finset K) := p.2.1 (Fintype.equivFin _ s)
def row (p : Data K A) (s : Finset K) := p.2.2 (Fintype.equivFin _ s)

variable (C : RingCode A R)
def U (p : Data K A) (s : Finset K) (j z : ℕ) := C.val (atEntry (row p s).1 j z)
def W (p : Data K A) (s : Finset K) (z l : ℕ) := C.val (atEntry (row p s).2.1 z l)
def F (p : Data K A) (s : Finset K) (i : K) (j l : ℕ) :=
  C.val (atEntry ((row p s).2.2 (Fintype.equivFin K i)).1 j l)
def G (p : Data K A) (s : Finset K) (i : K) (j l : ℕ) :=
  C.val (atEntry ((row p s).2.2 (Fintype.equivFin K i)).2 j l)

def Ok (p : Data K A) : Prop := Checks (dim p) p.1 (U C p) (W C p) (F C p) (G C p)

variable {d : Finset K → ℕ} {n : ℕ} (c : Cert K d n R)

def save : Data K A :=
  (n, fun t => d ((Fintype.equivFin _).symm t),
    fun t =>
      let s := (Fintype.equivFin (Finset K)).symm t
      (store C (c.u s),store C (c.w s),
       fun r =>
         let i := (Fintype.equivFin K).symm r
         (store C (c.a s i),store C (c.b s i))))

omit [Inhabited A] in
theorem dim_save : dim (save C c) = d := by
  funext s
  simp [dim,save]

omit [Inhabited A] in
theorem row_save (s : Finset K) :
    row (save C c) s = (store C (c.u s),store C (c.w s),fun r =>
      (store C (c.a s ((Fintype.equivFin K).symm r)),
       store C (c.b s ((Fintype.equivFin K).symm r)))) := by
  let g := fun t : Finset K => (store C (c.u t),store C (c.w t),fun r =>
      (store C (c.a t ((Fintype.equivFin K).symm r)),
       store C (c.b t ((Fintype.equivFin K).symm r))))
  exact congrArg g ((Fintype.equivFin (Finset K)).symm_apply_apply s)

omit [Inhabited A] in
theorem pair_save (s : Finset K) (i : K) :
    (row (save C c) s).2.2 (Fintype.equivFin K i) = (store C (c.a s i),store C (c.b s i)) := by
  rw [row_save]
  exact congrArg (fun t => (store C (c.a s t),store C (c.b s t)))
    ((Fintype.equivFin K).symm_apply_apply i)

theorem make_save :
    make d n (U C (save C c)) (W C (save C c)) (F C (save C c)) (G C (save C c)) = c := by
  cases c with
  | mk u w a b =>
    simp only [make, U,W,F,G]
    simp_rw [pair_save]
    simp only [row_save,at_store]

theorem ok_save (h : c.Valid) : Ok C (save C c) := by
  rw [Ok,dim_save,show (save C c).1 = n from rfl,← make_valid, make_save]
  exact h

theorem ok_make (p : Data K A) (h : Ok C p) :
    (make (dim p) p.1 (U C p) (W C p) (F C p) (G C p)).Valid :=
  (make_valid _ _ _ _ _ _).mpr h

end Amplify.U.RankCE
