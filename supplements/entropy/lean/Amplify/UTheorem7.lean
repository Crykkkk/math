import Amplify.USLimit
import Amplify.UTSection
import Amplify.UTCoCE
import Amplify.UTheorem1

/-! One compact section, simultaneous over entropy and every linear rank
cone. Rational linear forms are unnecessary even for the common section.
The final supporting slope selects a particular negative description. -/
noncomputable section
namespace Amplify.U
open Classical Stream
set_option synthInstance.maxSize 4096

namespace Stream
variable {d : ℕ} {K : Type} [Fintype K]

structure Forms (d : ℕ) (K : Type) where
  cost : Form K
  frame : Form K
  mass : Form K
  marked : Slots (Fin d) → Form K
  cap : ℕ

namespace Forms
variable (f : Forms d K) (S : Set (Profile K))

def feasible := {g ∈ S | eval f.cost g = 0 ∧ eval f.frame g ≤ f.cap ∧ eval f.mass g = 1}
def vec (g : Profile K) := imageAt f.marked g
def payload (g : Profile K) := lower (f.vec g)
def sliced (i : ℕ) := {g | g ∈ f.feasible S ∧ tangent i (f.vec g) = 0}

structure Exact : Prop where
  cost_nonnegative : ∀ g ∈ S, 0 ≤ eval f.cost g
  zero : ∀ g ∈ S, eval f.cost g = 0 → eval f.mass g = 0 → f.vec g = 0
  compact : IsCompact (f.feasible S)
  simultaneous : f.vec '' f.feasible S = convexHull ℝ (bank d)
  expose : ∀ i g, g ∈ f.feasible S → 0 ≤ tangent i (f.vec g) ∧
    (tangent i (f.vec g) = 0 ↔ f.vec g none = (Select.mark i : ℝ) ∧
      f.vec g (some none) = (Select.mark i : ℝ)^2)
  image : ∀ i, f.payload '' f.sliced S i = convexHull ℝ (indexed d i)
  marked_image : ∀ i, f.payload '' {g | g ∈ f.feasible S ∧
    f.vec g none = (Select.mark i:ℝ) ∧ f.vec g (some none) = (Select.mark i:ℝ)^2} =
      convexHull ℝ (indexed d i)
end Forms

variable {Q A : Type} [Fintype Q] [Fintype A]
def formsOf (p : Dev Q A (Slots (Fin d))) : Forms d (Key (table p)) :=
  ⟨defect (table p),frameRow (table p),readRow (table p) (read p none),
    fun j => readRow (table p) (read p (some j)),2 * budget Q (Slots (Fin d))⟩

theorem of_bank (p : Dev Q A (Slots (Fin d))) (e : p.accepts = universalBad d)
    {S : Set (Profile (Key (table p)))} (ok : S ⊆ admissible (Key (table p)))
    (b : BoundedImage p S) : (formsOf p).Exact S := by
  obtain ⟨c,h⟩ := b
  have eq : (formsOf p).feasible S =
      sectionSet (table p) S (read p) (2 * budget Q (Slots (Fin d))) := by
    simp only [Forms.feasible,formsOf,sectionSet,Nat.cast_mul,Nat.cast_ofNat]
  rw [e] at h
  have img : (formsOf p).vec '' (formsOf p).feasible S = convexHull ℝ (bank d) := by
    rw [eq]
    exact h
  exact ⟨fun _ g => (sound_of_admissible (ok g)).1,
    fun _ g z m => funext (upper_zero p (ok g) z m),eq.symm ▸ c,img,
    fun i _ hx => supporting img i hx,selected img,two_marks img⟩

def EffectiveCompact (P : Set (Fin d → ℝ)) :=
  IsCompact P ∧ (∀ x ∈ P, ∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    REPred (fun w => Disjoint (cube w) P)

theorem indexed_effective (d i : ℕ) : EffectiveCompact (indexed d i) :=
  ⟨indexed_compact _ _,fun _ h => indexed_unit h,indexed_re _ _⟩

theorem effective_iff {P : Set (Fin d → ℝ)} :
    EffectiveCompact P ↔ ∃ i, P = indexed d i := by
  constructor
  · rintro ⟨c,u,r⟩
    obtain ⟨i,e⟩ := indexed_surjective c u r
    exact ⟨i,e.symm⟩
  · rintro ⟨i,rfl⟩
    exact indexed_effective d i

end Stream

/-- Theorem 7. The single supporting equality realizes every compact
effective set up to convex hull. Empty sections are included. -/
theorem theorem7 (d : ℕ) :
    ∃ (K : Type) (_ : Fintype K) (f : Forms d K),
      f.Exact (entropyCone K) ∧
      (∀ (k : Type) [Field k], f.Exact (rankCone K k)) ∧
      ∀ P : Set (Fin d → ℝ), EffectiveCompact P → ∃ i,
        f.payload '' f.sliced (entropyCone K) i = convexHull ℝ P ∧
        ∀ (k : Type) [Field k], f.payload '' f.sliced (rankCone K k) i = convexHull ℝ P := by
  obtain ⟨Q,A,fq,fa,M,enc,fresh,ok⟩ := word_machine (universalBad d) (Stream.universal_re d)
  let p : Dev Q A (Slots (Fin d)) := ⟨M,enc,fun b => b,enc (fun _ => false)⟩
  have e : p.accepts = universalBad d := funext fun w => propext (ok w).symm
  obtain ⟨a,b⟩ := bounded_images p fresh
  have he := of_bank p e (S:=entropyCone _) (fun _ h => Or.inl h) a
  have hr : ∀ (k : Type) [Field k], (formsOf p).Exact (rankCone _ k) :=
    fun k f => of_bank p e (fun _ h => Or.inr ⟨k,f,h⟩) (b k)
  refine ⟨Key (table p),inferInstance,formsOf p,he,hr,?_⟩
  rintro P ⟨c,u,re⟩
  obtain ⟨i,rfl⟩ := indexed_surjective c u re
  exact ⟨i,he.image i,fun k _ => (hr k).image i⟩

end Amplify.U
