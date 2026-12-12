import Amplify.UMap

/-! Finite integer rows on the common space of subset coordinates. The empty
coordinate is allowed and evaluates to zero. Costs do not depend on the
representation of a Shannon valuation. -/
noncomputable section
namespace Amplify.U
open Finset Classical
variable {K L : Type}

abbrev Form (K : Type) := Finset K → ℤ
abbrev Profile (K : Type) := Finset K → ℝ

def profile [SemilatticeSup L] [OrderBot L] (H : L → ℝ) (v : K → L) : Profile K :=
  fun s => H (s.sup v)

def atom (s : Finset K) : Form K := fun t => if s = t then 1 else 0

def eval [Fintype K] (f : Form K) (h : Profile K) := ∑ t, (f t:ℝ) * h t

section
variable [Fintype K] (h : Profile K)
@[simp] theorem eval_atom (s : Finset K) : eval (atom s) h = h s := by
  simp [eval,atom]
@[simp] theorem eval_add (f g : Form K) : eval (f + g) h = eval f h + eval g h := by
  simp [eval,add_mul,sum_add_distrib]
@[simp] theorem eval_sub (f g : Form K) : eval (f - g) h = eval f h - eval g h := by
  simp [eval,sub_mul,sum_sub_distrib]
@[simp] theorem eval_zero : eval (0 : Form K) h = 0 := by simp [eval]
@[simp] theorem eval_sum {J : Type} (s : Finset J) (f : J → Form K) :
    eval (∑ i ∈ s, f i) h = ∑ i ∈ s, eval (f i) h := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,eval_add,ih]
end

inductive Test (K : Type) where
  | fd (x y : Finset K)
  | mi (x y : Finset K)
  | tc (f : Column → Finset K)
  deriving Fintype

def Test.form : Test K → Form K
  | .fd x y => atom (x ∪ y) - atom y
  | .mi x y => (atom x + atom y) - atom (x ∪ y)
  | .tc f => (∑ i, atom (f i)) - atom (univ.biUnion f)

variable [SemilatticeSup L] [OrderBot L]

def Test.val (H : L → ℝ) (v : K → L) : Test K → ℝ
  | .fd x y => condH H (x.sup v) (y.sup v)
  | .mi x y => Amplify.mi H (x.sup v) (y.sup v)
  | .tc f => Amplify.tc H univ (fun i => (f i).sup v)

theorem Test.eval_form [Fintype K] (H : L → ℝ) (v : K → L) (t : Test K) :
    eval t.form (profile H v) = t.val H v := by
  cases t <;> simp only [Test.form,eval_sub,eval_add,eval_atom,eval_sum,profile,
    Test.val,condH,Amplify.mi,Amplify.tc,sup_union,sup_biUnion]

theorem Test.nonneg {H : L → ℝ} (sh : Shannon H) (v : K → L) (t : Test K) :
    0 ≤ t.val H v := by
  cases t with
  | fd => exact sh.condH_nonneg _ _
  | mi => exact sh.mi_nonneg _ _
  | tc => exact sh.tc_nonneg _ _

variable {Q A I : Type} {T : Table Q A I}
def single (T : Table Q A I) : Values T (Finset (Key T)) := fun i => {i}

def syntactic (b : Test K → Prop) : Cost (Finset K) :=
  ⟨fun x y => b (.fd x y),fun x y => b (.mi x y),fun f => b (.tc f)⟩

variable [Fintype Q] [Fintype A] [Fintype I]

/-- Intersection of the finite, upward-closed family of sets meeting
the specification. Every test is selected at most once. -/
def needed (T : Table Q A I) (t : Test (Key T)) : Prop :=
  ∀ (b : Finset (Test (Key T))), Laws (syntactic (· ∈ b)) (single T) → t ∈ b

theorem syntax_of_needed {b : Test (Key T) → Prop}
    (h : ∀ t, needed T t → b t) : Laws (syntactic b) (single T) where
  indep := h _ (fun _ u => u.indep)
  packets z := h _ (fun _ u => u.packets z)
  unused z i c j e := h _ (fun _ u => u.unused z i c j e)
  single z := ⟨h _ (fun _ u => (u.single z).1),
    fun c q => h _ (fun _ u => (u.single z).2.1 c q),
    fun c i d => h _ (fun _ u => (u.single z).2.2.1 c i d),
    fun c i => h _ (fun _ u => (u.single z).2.2.2.1 c i),
    fun c => h _ (fun _ u => (u.single z).2.2.2.2 c)⟩
  bridge z i := ⟨fun c => h _ (fun _ u => (u.bridge z i).1 c),
    fun c => h _ (fun _ u => (u.bridge z i).2 c)⟩
  root z r c w := ⟨h _ (fun _ u => (u.root z r c w).1),
    h _ (fun _ u => (u.root z r c w).2.1),
    h _ (fun _ u => (u.root z r c w).2.2.1),
    fun j => ⟨h _ (fun _ u => ((u.root z r c w).2.2.2 j).1),
      fun g e => h _ (fun _ u => ((u.root z r c w).2.2.2 j).2.1 g e),
      fun g e => h _ (fun _ u => ((u.root z r c w).2.2.2 j).2.2.1 g e),
      fun e => ⟨h _ (fun _ u => (((u.root z r c w).2.2.2 j).2.2.2 e).1),
        h _ (fun _ u => (((u.root z r c w).2.2.2 j).2.2.2 e).2.1),
        h _ (fun _ u => (((u.root z r c w).2.2.2 j).2.2.2 e).2.2)⟩⟩⟩
  push z r c e j := h _ (fun _ u => u.push z r c e j)
  stationary z r c w := ⟨h _ (fun _ u => (u.stationary z r c w).1),
    h _ (fun _ u => (u.stationary z r c w).2.1),
    h _ (fun _ u => (u.stationary z r c w).2.2.1),
    fun j => ⟨h _ (fun _ u => ((u.stationary z r c w).2.2.2 j).1),
      h _ (fun _ u => ((u.stationary z r c w).2.2.2 j).2.1),
      h _ (fun _ u => ((u.stationary z r c w).2.2.2 j).2.2)⟩⟩
  tail z r c i e := ⟨h _ (fun _ u => (u.tail z r c i e).1),
    h _ (fun _ u => (u.tail z r c i e).2.1),
    fun j => ⟨fun d => h _ (fun _ u => ((u.tail z r c i e).2.2 j).1 d),
      h _ (fun _ u => ((u.tail z r c i e).2.2 j).2)⟩⟩

theorem needs_iff (H : L → ℝ) (v : Values T L) (δ : ℝ) :
    (∀ t, needed T t → Test.val H v t ≤ δ) ↔ Laws (bound H δ) v := by
  let b := fun t => Test.val H v t ≤ δ
  have hg := (substitute v).laws (bound H δ) (single T)
  have eq : (substitute v).f ∘ single T = v := by funext i; simp [single,substitute]
  rw [eq] at hg
  refine Iff.trans ?_ hg
  change (∀ t, needed T t → b t) ↔ Laws (syntactic b) (single T)
  refine ⟨fun h => syntax_of_needed h, ?_⟩
  intro h t ht
  let F := univ.filter b
  have he : (fun u => u ∈ F) = b := by funext u; simp [F]
  change b t
  rw [← he] at h ⊢
  exact ht F h

end Amplify.U
