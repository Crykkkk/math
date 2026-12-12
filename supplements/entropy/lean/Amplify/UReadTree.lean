import Amplify.UStep

/-! Error accounting for the finite lists of additions, repeats and shifts.
Each leaf is charged once, even if the same child is referenced elsewhere. -/
noncomputable section
namespace Amplify.U.Device
open Classical Finset Tree
variable {Q A B J : Type} [Fintype B] {d : Device Q A B J}
  {δ F : ℝ} {empty : d.State → ℝ} {N : ℕ}

omit [Fintype B] in
theorem inside {w : List B} (size : w.length ≤ N) (both : Bool) :
    Fits N both (-(w.length:ℤ)) (d.pile w) := by
  refine ⟨by omega,by omega,?_⟩
  intro i _
  cases i <;> simp [offset]
  omega

def atStack (c : Trace d.table δ F empty N) (w : List B) (u : d.State) :=
  c.d false (-(w.length:ℤ)) u (d.pile w)
def cost (δ : ℝ) (n : ℕ) := (n + 2 : ℝ) * (4096*δ)
def leaf (c : Trace d.table δ F empty N) (w : List B) : Base Q B J → ℝ
  | .run u => atStack c w (d.run u)
  | .value i => atStack c w (d.value i)
  | .child i b => atStack c (w++[b]) (d.value i)

variable (c : Trace d.table δ F empty N) {w : List B} (nn : 0 ≤ δ)

theorem cost_nn (h : 0 ≤ δ) (n : ℕ) : 0 ≤ cost δ n := by unfold cost; positivity

omit [Fintype B] in
theorem top_cost (h : 0 ≤ δ) (w : List B) :
    (((d.pile w) true).length + 1 : ℝ) * (4096*δ) ≤ cost δ w.length := by
  simp only [pile_right,List.length_map,List.length_reverse,cost]
  gcongr; norm_num

include nn in
theorem leaf_bound (size : w.length+1 ≤ N) (a : Base Q B J) :
    |atStack c w (.inl a) - leaf c w a| ≤ cost δ w.length := by
  have nonneg := cost_nn nn w.length
  cases a with
  | run q => simpa only [leaf,run,sub_self,abs_zero] using nonneg
  | value i => simpa only [leaf,value,sub_self,abs_zero] using nonneg
  | child i b =>
    have h' := inside (d:=d) (w:=w++[b]) (N:=N) (by simpa using size) false
    have sz : (-((w++[b]).length:ℤ)) = -(w.length:ℤ)-1 := by simp; omega
    rw [sz,pile_append] at h'
    have y := c.child (x:=d.child i b) (y:=d.value i) (b:=d.enc b)
      (st:=d.pile w) (z:=-(w.length:ℤ))
      ⟨.down i b _,rfl⟩ ⟨.up i b,rfl⟩ (inside (by omega) false) h'
    simp only [pile_right,List.length_map,List.length_reverse] at y
    rw [leaf,atStack,atStack,d.pile_append,sz]
    exact y

include nn in
theorem plus_bound (size : w.length ≤ N) {x y z : d.State}
    (h : ∀ t rev, Trace.Has d.table (Gate.plus d.pad t x y z rev)) :
    |atStack c w x + atStack c w y - atStack c w z| ≤ cost δ w.length :=
  (c.plus (h _) (inside size false)).trans (top_cost nn w)

theorem tri_abs {x y z a b : ℝ} (h : |x-y| ≤ a) (k : |y-z| ≤ b) : |x-z| ≤ a+b :=
  (abs_sub_le x y z).trans (add_le_add h k)

include nn in
theorem accumulate (size : w.length+1 ≤ N) (s : Side J) (n : ℕ) (hn : n ≤ (d.terms s).length) :
    |atStack c w (d.acc s n hn) - (((d.terms s).take n).map (leaf c w)).sum| ≤
      (2*(n:ℝ)+1) * cost δ w.length := by
  induction n with
  | zero =>
    have a := plus_bound c nn (w:=w) (by omega) (x:=d.zero s) (y:=d.zero s) (z:=d.zero s)
      (fun t rev => ⟨.start s t rev,rfl⟩)
    simpa [zero] using a
  | succ n ih =>
    have a := plus_bound c nn (w:=w) (by omega)
      (x:=d.acc s n (Nat.le_of_succ_le hn))
      (y:=.inl (d.terms s)[n]) (z:=d.acc s (n+1) hn)
      (fun t rev => ⟨.add s ⟨n,hn⟩ t rev,rfl⟩)
    rw [List.take_succ_eq_append_getElem hn,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton, Nat.cast_succ]
    have b := leaf_bound c nn size (d.terms s)[n]
    have h := ih (Nat.le_of_succ_le hn)
    rw [abs_le] at a b h ⊢
    constructor <;> linarith only [a.1,a.2,b.1,b.2,h.1,h.2]

include nn in
theorem total_bound (size : w.length+1 ≤ N) (s : Side J) :
    |atStack c w (d.total s) - d.sum (leaf c w) s| ≤
      (2*((d.terms s).length:ℝ)+1) * cost δ w.length := by
  simpa only [total,sum,List.take_length] using
    accumulate c nn size s (d.terms s).length le_rfl

variable [Fintype J]
def budget (d : Device Q A B J) :=
  3 + 2 * ∑ s : Side J, (d.terms s).length

include nn in
theorem charges (size : w.length+1 ≤ N) (i : Option J) :
    |d.sum (leaf c w) (i,false) - d.sum (leaf c w) (i,true)| ≤
      (d.budget:ℝ) * cost δ w.length := by
  have a : |atStack c w (d.total (i,false)) - atStack c w (d.total (i,true))| ≤
      cost δ w.length :=
    (c.same (a:=d.pad) (fun rev => ⟨.equate i _ rev,rfl⟩)
      (inside (d:=d) (w:=w) (by omega) false)).trans (top_cost nn w)
  have l := total_bound c nn size (i,false)
  have r := total_bound c nn size (i,true)
  rw [abs_sub_comm] at l
  have b : (d.terms (i,false)).length + (d.terms (i,true)).length ≤
      ∑ s : Side J, (d.terms s).length := by
    have g := sum_le_sum_of_subset (f:=fun s => (d.terms s).length)
      (subset_univ ({(i,false),(i,true)} : Finset (Side J)))
    simpa using g
  refine (tri_abs (tri_abs l a) r).trans ?_
  rw [budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  have h := Nat.cast_le (α:=ℝ) |>.mpr b
  rw [Nat.cast_add] at h
  linarith only [mul_le_mul_of_nonneg_right h (cost_nn nn w.length)]

end Amplify.U.Device
