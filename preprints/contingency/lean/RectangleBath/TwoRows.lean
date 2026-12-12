import RectangleBath.Intervals
import Mathlib.Data.Fintype.Pi

/-! Uniform two-row contingency tables. A state gives the first coordinate
of every column. Subtraction from the capacity gives the other coordinate.
The pairs are unordered, with the lower index written first. -/
noncomputable section
namespace RectangleBath.Two
open Finset
variable {n : ℕ}

abbrev Table (c : Fin n → ℕ) (r : ℕ) :=
  {x : ∀ i, Fin (c i + 1) // (∑ i, (x i).val) = r}
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

variable {c : Fin n → ℕ} {r : ℕ}
def X (x : Table c r) (i : Fin n) : ℕ := (x.val i).val
def d (x y : Table c r) := ∑ i, (X x i - X y i)
def out (i j : Fin n) (x : Table c r) (k : Fin n) : ℕ :=
  if k = i ∨ k = j then 0 else X x k
def seen (p : Pair n) (x : Table c r) := out p.val.1 p.val.2 x

lemma bound (x : Table c r) (i : Fin n) : X x i ≤ c i :=
  Nat.le_of_lt_succ (x.val i).isLt
lemma total (x : Table c r) : ∑ i, X x i = r := x.property

lemma state_eq {x y : Table c r} (he : ∀ i, X x i = X y i) : x = y :=
  Subtype.ext (funext fun i => Fin.ext (he i))

lemma symm (x y : Table c r) : d x y = d y x := by
  have h : d x y + r = d y x + r := by
    calc
      d x y + r = ∑ i, (X x i - X y i + X y i) := by rw [sum_add_distrib, total]; rfl
      _ = ∑ i, (X y i - X x i + X x i) := sum_congr rfl fun i _ => by omega
      _ = _ := by rw [sum_add_distrib, total]; rfl
  omega

lemma zero {x y : Table c r} (h : d x y = 0) : x = y := by
  have h' : d y x = 0 := (symm y x).trans h
  apply state_eq
  intro i
  have a : X x i - X y i ≤ d x y :=
    single_le_sum (f := fun k => X x k - X y k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have b : X y i - X x i ≤ d y x :=
    single_le_sum (f := fun k => X y k - X x k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

def rest (i j : Fin n) := (univ.erase i).erase j

lemma split (i j : Fin n) (hij : i ≠ j) (f : Fin n → ℕ) :
    (∑ k, f k) = (∑ k ∈ rest i j, f k) + f j + f i := by
  rw [rest, sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),
    sum_erase_add _ _ (mem_univ i)]

lemma out_iff {i j : Fin n} {x y : Table c r} :
    out i j x = out i j y ↔ ∀ k ∈ rest i j, X x k = X y k := by
  constructor
  · intro e k hk
    simp only [rest, mem_erase, mem_univ, and_true] at hk
    simpa [out,hk.1,hk.2] using congrFun e k
  · intro h
    funext k
    by_cases hi : k = i
    · simp [out,hi]
    by_cases hj : k = j
    · simp [out,hj]
    simpa [out,hi,hj] using h k (by simp [rest,hi,hj])

lemma pair_sum {i j : Fin n} (hij : i ≠ j) {x y : Table c r}
    (e : out i j x = out i j y) : X x i + X x j = X y i + X y j := by
  have h := (total x).trans (total y).symm
  rw [split i j hij (X x), split i j hij (X y), sum_congr rfl (out_iff.mp e)] at h
  exact (Nat.add_comm _ _).trans ((Nat.add_left_cancel (by
    rw [Nat.add_assoc, Nat.add_assoc] at h
    exact h)).trans (Nat.add_comm _ _))

lemma fill {i j : Fin n} (hij : i ≠ j) (x : Table c r) (a b : ℕ)
    (ha : a ≤ c i) (hb : b ≤ c j) (hs : a+b = X x i + X x j) :
    ∃ y : Table c r, out i j y = out i j x ∧ X y i = a ∧ X y j = b := by
  let v := fun k => if k = i then a else if k = j then b else X x k
  have hv (k) : v k < c k + 1 := by
    by_cases hi : k = i
    · subst k; simp [v, Nat.lt_succ_of_le ha]
    by_cases hj : k = j
    · subst k; simp [v, hij.symm, Nat.lt_succ_of_le hb]
    simp [v, hi, hj, Nat.lt_succ_of_le (bound x k)]
  have hr (k) (hk : k ∈ rest i j) : v k = X x k := by
    simp only [rest, mem_erase, mem_univ, and_true] at hk
    simp [v,hk.1,hk.2]
  have he : (∑ k, v k) = r := by
    apply Eq.trans _ (total x)
    rw [split i j hij, sum_congr rfl hr, split i j hij (X x)]
    have hvj : v j = b := by simp [v,hij.symm]
    have hvi : v i = a := by simp [v]
    rw [hvj,hvi,Nat.add_assoc,Nat.add_assoc,Nat.add_comm b a,hs,Nat.add_comm (X x i)]
  let y : Table c r := ⟨fun k => ⟨v k,hv k⟩,he⟩
  exact ⟨y, out_iff.mpr hr, by simp [X,y,v], by simp [X,y,v,hij.symm]⟩

lemma excess {x y : Table c r} (h : 0 < d x y) : ∃ i, X y i < X x i := by
  by_contra! hn
  have he : d x y = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hn i)
  omega

lemma descend {x y : Table c r} (h : 0 < d x y) :
    ∃ z, d x z = 1 ∧ d z y + 1 = d x y ∧ ∃ p : Pair n, seen p x = seen p z := by
  obtain ⟨i,hi⟩ := excess h
  obtain ⟨j,hj⟩ := excess (x := y) (y := x) (by rw [symm]; exact h)
  have hij : i ≠ j := by intro e; subst j; omega
  obtain ⟨z,e,zi,zj⟩ := fill hij x (X x i-1) (X x j+1)
    (by have := bound x i; omega) (by have := bound y j; omega) (by omega)
  have hr := out_iff.mp e
  refine ⟨z,?_,?_,?_⟩
  · have ht : (∑ k ∈ rest i j, (X x k - X z k)) = 0 :=
      sum_eq_zero fun k hk => by rw [hr k hk, Nat.sub_self]
    rw [d, split i j hij, ht]
    omega
  · have ht : (∑ k ∈ rest i j, (X z k - X y k)) = ∑ k ∈ rest i j, (X x k - X y k) :=
      sum_congr rfl fun k hk => by rw [hr k hk]
    rw [d,d,split i j hij, split i j hij (fun k => X x k - X y k), ht]
    omega
  · rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨⟨(i,j),h⟩,e.symm⟩
    · refine ⟨⟨(j,i),h⟩,?_⟩
      change out j i x = out j i z
      funext k
      simpa only [out, or_comm] using congrFun e.symm k

lemma routes (x y : Table c r) : Route d x y (d x y) := by
  generalize h : d x y = k
  induction k generalizing x with
  | zero =>
    have := zero h
    subst x
    exact Route.nil _
  | succ k ih =>
    obtain ⟨z,e,g,_⟩ := descend (x := x) (y := y) (by omega)
    exact Route.cons e (ih z (by omega))

lemma meet (x y : Table c r) (h : d x y = 1) : ∃ p : Pair n, seen p x = seen p y := by
  obtain ⟨z,_,g,p,e⟩ := descend (x := x) (y := y) (by omega)
  have he : z = y := zero (by omega)
  exact ⟨p,he ▸ e⟩


def lo (i j : Fin n) (x : Table c r) := X x i + X x j - c j
def hi (i j : Fin n) (x : Table c r) := min (c i) (X x i + X x j)
def len (i j : Fin n) (x : Table c r) := hi i j x + 1 - lo i j x
lemma in_range (x : Table c r) (i j : Fin n) :
    lo i j x ≤ X x i ∧ X x i ≤ hi i j x := by
  have a := bound x i
  have b := bound x j
  unfold lo hi
  omega

lemma len_pos (x : Table c r) (i j : Fin n) : 0 < len i j x := by
  have := in_range x i j
  unfold len
  omega

lemma determined {i j : Fin n} (hij : i ≠ j) {x y : Table c r}
    (e : out i j x = out i j y) (a : X x i = X y i) : x = y := by
  have hs := pair_sum hij e
  apply state_eq
  intro k
  by_cases hk : k = i
  · subst k; exact a
  by_cases hj : k = j
  · subst k; omega
  exact out_iff.mp e k (by simp [rest,hk,hj])

lemma interval (x : Table c r) {i j : Fin n} (hij : i ≠ j) :
    ∃ A : ℕ → Table c r,
      (∀ k < len i j x, out i j (A k) = out i j x ∧ X (A k) i = lo i j x+k) ∧
      (∀ f, cond (out i j) f x = (∑ k ∈ range (len i j x), f (A k)) / len i j x) := by
  have step (k : ℕ) : ∃ y : Table c r, k < len i j x →
      out i j y = out i j x ∧ X y i = lo i j x+k := by
    by_cases hk : k < len i j x
    · unfold len hi at hk
      have hl : X x i + X x j - c j ≤ lo i j x+k := Nat.le_add_right _ _
      obtain ⟨y,e,h,_⟩ := fill hij x (lo i j x+k) (X x i + X x j - (lo i j x+k))
        (by omega) (by omega) (by omega)
      exact ⟨y,fun _ => ⟨e,h⟩⟩
    · exact ⟨x,fun h => False.elim (hk h)⟩
  choose A hA using step
  have mem (k) (hk : k ∈ range (len i j x)) : A k ∈ block (out i j) x :=
    mem_filter.mpr ⟨mem_univ _,(hA k (mem_range.mp hk)).1⟩
  have inj (k) (hk : k ∈ range (len i j x)) (l) (hl : l ∈ range (len i j x))
      (e : A k = A l) : k = l := by
    have kx := (hA k (mem_range.mp hk)).2
    have lx := (hA l (mem_range.mp hl)).2
    rw [e] at kx
    omega
  have onto (y) (hy : y ∈ block (out i j) x) :
      ∃ k, ∃ _ : k ∈ range (len i j x), A k = y := by
    have e := (mem_filter.mp hy).2
    have h := pair_sum hij e
    have hs : lo i j x ≤ X y i ∧ X y i ≤ hi i j x := by
      have g := in_range y i j
      unfold lo hi at g ⊢
      rw [h] at g
      exact g
    let k := X y i - lo i j x
    have hk : k < len i j x := by unfold k len; omega
    obtain ⟨e',hv⟩ := hA k hk
    exact ⟨k,mem_range.mpr hk,determined hij (e'.trans e.symm)
      (by rw [hv]; exact Nat.add_sub_of_le hs.1)⟩
  refine ⟨A,hA,fun f => ?_⟩
  have hc := Finset.card_bij (fun k _ => A k) mem inj onto
  have he := Finset.sum_bij (f := fun k => f (A k)) (g := f) (fun k _ => A k) mem inj onto
    (fun _ _ => rfl)
  rw [cond, ← he, ← hc, card_range]


lemma ordered_pair {i j : Fin n} (hij : i ≠ j) (x y : Table c r)
    (hxy : d x y = 1) (hs : X x i + X x j ≤ X y i + X y j) :
    Pairing (out i j) d x y := by
  have hyx := (symm y x).trans hxy
  have up : X y i + X y j ≤ X x i + X x j + 1 := by
    rw [d, split i j hij] at hyx
    omega
  obtain ⟨A,ha,ma⟩ := interval x hij
  obtain ⟨B,hb,mb⟩ := interval y hij
  have e₁ := in_range x i j
  have e₂ := in_range y i j
  have h₁ : lo i j x ≤ lo i j y := by unfold lo; omega
  have h₂ : lo i j y ≤ lo i j x + 1 := by unfold lo; omega
  have h₃ : hi i j x ≤ hi i j y := by unfold hi; omega
  have h₄ : hi i j y ≤ hi i j x + 1 := by unfold hi; omega
  refine interval_pairing _ _ _ _ (len_pos x i j) (len_pos y i j)
    h₁ h₂ (by unfold len; omega) (by unfold len; omega) A B ma mb ?_
  intro k hk l hl a b same
  obtain ⟨ea,va⟩ := ha k hk
  obtain ⟨eb,vb⟩ := hb l hl
  have hA := pair_sum hij ea
  have hB := pair_sum hij eb
  have hi' : X (A k) i ≤ X (B l) i := by omega
  have hj' : X (A k) j ≤ X (B l) j := by
    by_cases e : X x i + X x j = X y i + X y j
    · have el : lo i j x = lo i j y := by unfold lo; rw [e]
      have ee := same (by unfold len hi; rw [e,el])
      omega
    · omega
  have hle : d (A k) (B l) ≤ d x y := by
    unfold d
    apply sum_le_sum
    intro t _
    by_cases hti : t = i
    · subst t; omega
    by_cases htj : t = j
    · subst t; omega
    have ht : t ∈ rest i j := by simp [rest,hti,htj]
    rw [out_iff.mp ea t ht,out_iff.mp eb t ht]
  by_cases z : d (A k) (B l) = 0
  · exact Or.inl (zero z)
  · exact Or.inr (by omega)

lemma coupling (p : Pair n) (x y : Table c r) (hxy : d x y = 1) : Pairing (seen p) d x y := by
  let i := p.val.1
  let j := p.val.2
  have hij : i ≠ j := ne_of_lt p.property
  rcases le_total (X x i + X x j) (X y i + X y j) with h|h
  · exact ordered_pair hij x y hxy h
  · exact (ordered_pair hij y x ((symm y x).trans hxy) h).reverse symm

/-- Coefficient one, for all finite capacities and feasible first row sums.
The positivity and normalization restrictions concern the density alone. -/
theorem factor [Nonempty (Table c r)] (hn : 2 ≤ n) {f : Table c r → ℝ}
    (hf : Dens (uniform (Table c r)) f) :
    H (uniform (Table c r)) f ≤ ∑ p : Pair n,
      (H (uniform (Table c r)) f - H (uniform (Table c r)) (cond (seen p) f)) := by
  letI : Nonempty (Pair n) :=
    ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),show (0:ℕ) < 1 from Nat.zero_lt_one⟩⟩
  exact coalescing_scan seen d routes meet coupling hf

end RectangleBath.Two
