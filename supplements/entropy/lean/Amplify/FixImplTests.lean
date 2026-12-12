import Amplify.FixImplMap
import Amplify.FixImplCompile

/-! Select the finite test set by the least predicate closed under every
listed instance of a local test. The test law characterization is exact
in both directions on every finite experiment. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

variable [Fintype Q] [Fintype A]

def single (M : Machine Q A) : Values M (Finset (Key M)) := fun i => {i}

def syntactic {K : Type} (b : Test K → Prop) : Cost (Finset K) :=
  ⟨fun x y => b (.fd x y),fun x y => b (.mi x y),fun f => b (.tc f)⟩

def needed (M : Machine Q A) (a : A) (t : Test (Key M)) : Prop :=
  ∀ b, Laws (syntactic b) a (single M) → b t

theorem syntax_of_needed {b : Test (Key M) → Prop}
    (h : ∀ t, needed M a t → b t) : Laws (syntactic b) a (single M) where
  indep := h _ (fun _ u => u.indep)
  single z := ⟨h _ (fun _ u => (u.single z).1),
    fun c q => h _ (fun _ u => (u.single z).2.1 c q),
    fun c i d => h _ (fun _ u => (u.single z).2.2 c i d)⟩
  bridge z i := ⟨fun c => h _ (fun _ u => (u.bridge z i).1 c),
    fun c => h _ (fun _ u => (u.bridge z i).2 c)⟩
  root z r c := ⟨h _ (fun _ u => (u.root z r c).1),
    h _ (fun _ u => (u.root z r c).2.1),
    h _ (fun _ u => (u.root z r c).2.2.1),
    fun j => ⟨h _ (fun _ u => ((u.root z r c).2.2.2 j).1),
      fun e => h _ (fun _ u => ((u.root z r c).2.2.2 j).2.1 e),
      fun e => h _ (fun _ u => ((u.root z r c).2.2.2 j).2.2.1 e),
      fun e => ⟨h _ (fun _ u => (((u.root z r c).2.2.2 j).2.2.2 e).1),
        h _ (fun _ u => (((u.root z r c).2.2.2 j).2.2.2 e).2.1),
        h _ (fun _ u => (((u.root z r c).2.2.2 j).2.2.2 e).2.2)⟩⟩⟩
  push z r c e j := h _ (fun _ u => u.push z r c e j)
  tail z r c i e := ⟨h _ (fun _ u => (u.tail z r c i e).1),
    h _ (fun _ u => (u.tail z r c i e).2.1),
    fun j => ⟨fun d => h _ (fun _ u => ((u.tail z r c i e).2.2 j).1 d),
      h _ (fun _ u => ((u.tail z r c i e).2.2 j).2)⟩⟩

variable [SemilatticeSup L] [OrderBot L]
theorem needs_iff (H : L → ℝ) (v : Values M L) (δ : ℝ) :
    (∀ t, needed M a t → Test.val H v t ≤ δ) ↔ Laws (bound H δ) a v := by
  let b := fun t => Test.val H v t ≤ δ
  have hg := (substitute v).laws (bound H δ) (a:=a) (single M)
  have eq : (substitute v).f ∘ single M = v := by funext i; simp [single,substitute]
  rw [eq] at hg
  exact Iff.trans ⟨fun h => syntax_of_needed (b:=b) h, fun h t ht => ht b h⟩ hg

omit [Fintype Q] [Fintype A] in
def ztest (M : Machine Q A) (z : Bool) (c : Column) : Test (Key M) :=
  let u := site (single M) z
  .fd (u (.x c)) (u (.state c .load) ⊔ u (.digit c false none) ⊔ u (.digit c true none))

def ctest (M : Machine Q A) (z : Bool) (c : Column) : Test (Key M) :=
  let u := site (single M) z
  .fd (u (.x c)) (u (.state c .back) ⊔ u (.digit c true none))

def dtest (M : Machine Q A) (z : Bool) (c : Column) : Test (Key M) :=
  let u := site (single M) z
  .fd (u (.x c)) (u (.state c .load))

section
omit [Fintype Q] [Fintype A]
variable (H : L → ℝ) (v : Values M L) (z : Bool) (c : Column)

theorem zval : Test.val H v (ztest M z c) = condH H (site v z (.x c))
    (site v z (.state c .load) ⊔ site v z (.digit c false none) ⊔ site v z (.digit c true none)) := by
  simp only [ztest,Test.val,single,site,Finset.sup_singleton,Finset.sup_union,
    show ∀ x y : Finset (Key M), x ⊔ y = x ∪ y from fun _ _ => rfl]

theorem cval : Test.val H v (ctest M z c) = condH H (site v z (.x c))
    (site v z (.state c .back) ⊔ site v z (.digit c true none)) := by
  simp only [ctest,Test.val,single,site,Finset.sup_singleton,Finset.sup_union,
    show ∀ x y : Finset (Key M), x ⊔ y = x ∪ y from fun _ _ => rfl]

theorem dval : Test.val H v (dtest M z c) =
    condH H (site v z (.x c)) (site v z (.state c .load)) := by
  simp [dtest,Test.val,single,site]

end
end Amplify.Fixed.Impl
