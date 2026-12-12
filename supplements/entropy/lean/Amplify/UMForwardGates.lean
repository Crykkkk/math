import Amplify.USProgram
import Amplify.UTGlobal
import Amplify.UReadTree
import Amplify.UMStream

/-! Exact evaluation of the addition, equality, cap and shift gates in the streaming table. -/
noncomputable section
namespace Amplify.U.Stream.Forward
open Classical Finset
variable {Q A J : Type} [Fintype J] {d : Dev Q A J} {F : ℝ} {e : State Q J → ℝ}
variable (p : GlobalTrace (table d) 0 F e)

def level (w : Word J) (q : State Q J) := p.d false (-(w.length:ℤ)) q (d.pile w)
def mass (w : Word J) := level p w (read d none)
def digits (w : Word J) (j : J) := level p w (read d (some j))

theorem nn (w : Word J) (q : State Q J) : 0 ≤ level p w q := (p.bounds _ _ _ _).1

theorem root (q : State Q J) : level p [] q = e q := by
  simp only [level,List.length_nil,Nat.cast_zero,neg_zero,Device.pile_nil,p.read]

theorem plus (w : Word J) {a b c : State Q J}
    (hr : ∀ t rev, Trace.Has (table d) (Gate.plus d.pad t a b c rev)) :
    level p w a + level p w b = level p w c := by
  have ht := (p.window w.length).plus (hr _) (Device.inside (d:=d) (w:=w) le_rfl false)
  simp only [mul_zero] at ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))

theorem cap (w : Word J) (j : J) : digits p w j ≤ mass p w := by
  have h := plus p w (a:=read d (some j)) (b:=slack j) (c:=read d none)
    (fun t rev => ⟨.cap j t rev,rfl⟩)
  exact le_trans (le_add_of_nonneg_right (nn p w (slack j))) h.le

theorem shift (w : Word J) (i : Option J) (b : J → Bool) :
    level p w (.inl (.shift i b)) = level p (w ++ [b]) (read d i) := by
  have h' := Device.inside (d:=d) (w:=w ++ [b]) (N:=w.length+1) (by simp) false
  have he : (-((w++[b]).length:ℤ)) = -(w.length:ℤ)-1 := by simp; omega
  rw [he,d.pile_append] at h'
  have ht := (p.window (w.length+1)).child (x:=child i b) (y:=read d i) (b:=d.enc b)
    (st:=d.pile w) (z:=-(w.length:ℤ))
    ⟨.down i b _,rfl⟩ ⟨.up i b,rfl⟩ (Device.inside (by omega) false) h'
  rw [level,level,he,d.pile_append]
  simp only [mul_zero] at ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))

theorem accumulate (w : Word J) (i : Option J) (n : ℕ) (hn : n ≤ (terms Q i).length) :
    level p w (acc i n hn) =
      (((terms Q i).take n).map (fun b => level p w (.inl b))).sum := by
  induction n with
  | zero =>
    have h := plus p w (a:=zero i) (b:=zero i) (c:=zero i)
      (fun t rev => ⟨.start i t rev,rfl⟩)
    have hz := add_eq_right.mp h
    simpa [zero] using hz
  | succ n ih =>
    have h := plus p w (a:=acc i n (Nat.le_of_succ_le hn))
      (b:=.inl (terms Q i)[n]) (c:=acc i (n+1) hn)
      (fun t rev => ⟨.add i ⟨n,hn⟩ t rev,rfl⟩)
    rw [← h,ih,List.take_succ_eq_append_getElem hn,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton]

theorem eval_terms (w : Word J) (i : Option J) :
    level p w (read d i) = sum (fun b => level p w (.inl b)) i := by
  have ht := (p.window w.length).same (a:=d.pad) (x:=read d i) (y:=total i)
    (fun rev => ⟨.same i _ rev,rfl⟩) (Device.inside (d:=d) (w:=w) le_rfl false)
  simp only [mul_zero] at ht
  have h : level p w (read d i) = level p w (total i) :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))
  rw [h,total,accumulate,List.take_length]
  rfl

theorem recurrence : Rec (mass p) (digits p) where
  nn _ := nn p _ _
  bounds _ _ := ⟨nn p _ _,cap p _ _⟩
  mass w := by
    rw [mass,eval_terms,sum_mass]
    simp only [shift,nsmul_eq_mul,Nat.cast_ofNat,mass]
  digit w j := by
    rw [digits,eval_terms,sum_digit]
    simp only [shift,digits,mass]

end Amplify.U.Stream.Forward

