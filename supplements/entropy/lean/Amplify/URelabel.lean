import Amplify.UImage
import Amplify.UTBitCone

/-! Equivalence with the convention of n numbered variables and 2^n−1
matrix columns. All changes of index preserve the actual source models. -/
noncomputable section
namespace Amplify.U
open Classical Finset

namespace Rename
variable {K L J : Type} (e : L ≃ K)

def pull (h : Profile K) : Profile L := fun s => h (e.finsetCongr s)

theorem pull_profile {D : Type} [SemilatticeSup D] [OrderBot D] (H : D → ℝ) (v : K → D) :
    pull e (profile H v) = profile H (v ∘ e) := by
  funext s
  rw [pull,profile,Equiv.finsetCongr_apply,sup_map]
  rfl

theorem binary {g : Profile K} (m : g ∈ binaryRaw K) : pull e g ∈ binaryRaw L := by
  obtain ⟨X,Y,fx,fy,ax,mx,ay,my,v,rfl⟩ := m
  exact ⟨X,Y,fx,fy,ax,mx,ay,my,v ∘ e,pull_profile e _ _⟩
theorem rank {k : Type} [Field k] {g : Profile K} (m : g ∈ rankRaw K k) :
    pull e g ∈ rankRaw L k := by
  obtain ⟨V,av,mv,fv,v,rfl⟩ := m
  exact ⟨V,av,mv,fv,v ∘ e,pull_profile e _ _⟩
theorem entropy {g : Profile K} (m : g ∈ entropyRaw K) : pull e g ∈ entropyRaw L := by
  obtain ⟨X,fx,μ,v,rfl⟩ := m
  exact ⟨X,fx,μ,v ∘ e,pull_profile e _ _⟩

theorem cone {S : Set (Profile K)} {T : Set (Profile L)} (base : ∀ x ∈ S, pull e x ∈ T)
    {g} (m : g ∈ closedCone S) : pull e g ∈ closedCone T := by
  have ct : Continuous (pull e) := continuous_pi fun _ => continuous_apply _
  refine closure_minimal (s:={x | Hull S x}) (t:=pull e ⁻¹' closedCone T)
    ?_ (isClosed_closure.preimage ct) m
  intro x hx
  change Hull S x at hx
  change pull e x ∈ closedCone T
  induction hx with
  | zero => exact closedCone.zero _
  | basic h => exact closedCone.basic (base _ h)
  | add _ _ a b => exact closedCone.add a b
  | scale _ hc _ a => exact closedCone.scale hc a

theorem admiss {g : Profile K} (m : g ∈ admissible K) : pull e g ∈ admissible L := by
  rcases m with h | ⟨k,f,h⟩
  · exact Or.inl (cone e (fun _ hx => entropy e hx) h)
  · exact Or.inr ⟨k,f,cone e (fun _ hx => rank e hx) h⟩

variable [Fintype K] [Fintype L]
def row (f : Form K) : Form L := fun s => f (e.finsetCongr s)

theorem eval_row (f : Form K) (g : Profile K) : eval (row e f) (pull e g) = eval f g :=
  Fintype.sum_equiv e.finsetCongr _ _ (fun _ => rfl)

theorem eval_swap (f : Form K) (g : Profile L) : eval (row e f) g = eval f (pull e.symm g) := by
  rw [← eval_row e f (pull e.symm g)]
  have inv : pull e (pull e.symm g) = g := by
    funext s
    simp only [pull,← Equiv.finsetCongr_symm,Equiv.symm_apply_apply]
  rw [inv]

variable {S : Set (Profile K)} {T : Set (Profile L)} {cost : Form K}
    {m : J → Form K} {x : J → ℝ}

theorem lift (base : ∀ g ∈ S, pull e g ∈ T) (h : Lift S cost m x) :
    Lift T (row e cost) (row e ∘ m) x := by
  obtain ⟨g,hg,z,c,hc,r⟩ := h
  refine ⟨_,base _ hg,by rw [eval_row,z],c,hc,?_⟩
  rw [← r]
  exact funext fun j => eval_row e (m j) g

theorem represents {D : Set (J → ℝ)} (h : Represents D cost m) :
    Represents D (row e cost) (row e ∘ m) where
  upper g hg := by
    rw [show imageAt (row e ∘ m) g = imageAt m (pull e.symm g) from
      funext fun j => eval_swap e (m j) g]
    exact h.upper _ (admiss e.symm hg)
  binary x hx := lift e (fun _ p => binary e p) (h.binary _ hx)
  ranks x hx k _ := lift e (fun _ p => rank e p) (h.ranks _ hx k)
end Rename

abbrev ColumnSet (n : ℕ) := {s : Finset (Fin n) // s ≠ ∅}
abbrev MatrixRows (n d : ℕ) := Fin d → ColumnSet n → ℤ

theorem columns (n : ℕ) : Fintype.card (ColumnSet n) = 2^n-1 := by
  classical
  change Fintype.card {s : Finset (Fin n) // ¬s = ∅} = _
  rw [Fintype.card_subtype_compl,Fintype.card_finset,Fintype.card_fin]
  simp

def matrixAt {n d} (m : MatrixRows n d) (h : Profile (Fin n)) (j : Fin d) :=
  ∑ s, (m j s:ℝ) * h s.val

def trim {n d} (m : Fin d → Form (Fin n)) : MatrixRows n d := fun j s => m j s.val

theorem trim_eq {n d} (m : Fin d → Form (Fin n)) {h : Profile (Fin n)}
    (mem : h ∈ admissible (Fin n)) : matrixAt (trim m) h = imageAt m h := by
  have z : h ∅ = 0 := by
    rcases mem with hx|⟨k,f,hx⟩
    · exact (CommonBit.entropy _).normalized _ hx
    · exact (CommonBit.rank _ k).normalized _ hx
  funext j
  unfold imageAt eval
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : Finset (Fin n) => s = ∅)]
  conv_rhs =>
    lhs
    rw [sum_eq_zero (fun s _ => by rw [s.property,z,mul_zero])]
  rw [zero_add]
  rfl

end Amplify.U
