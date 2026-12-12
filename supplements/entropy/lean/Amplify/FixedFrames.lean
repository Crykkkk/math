import Amplify.FixedMasks
import Amplify.FixedFlow

/-! Exact entropies of the three boundary statistics for 34 independent
binary frames. Extra coordinates (execution roots and digit vectors)
are completely unrestricted in size. -/
noncomputable section
namespace Amplify.Fixed.Frame
open Classical Obs Rect
variable {I : Type} [Fintype I]

abbrev Space (I : Type) := Sample Bool (I → Fin 2)
abbrev H (I : Type) [Fintype I] := (Law.uniform (Space I)).H

def X (z : Bool) (c : Column) : Obs (Space I) := read fun x => x z c
def block (z : Bool) (c : Column) (s : Set I) (x : Space I) : s → Fin 2 :=
  fun i => x z c i.val
def hide (z : Bool) (c : Column) (s : Set I) : Obs (Space I) := read (block z c sᶜ)

omit [Fintype I] in
theorem stable (z : Bool) (c : Column) (s : Set I) :
    CQ.Stable (block z c s) := by
  intro x y d
  exact add_left_inj (block z c s d)

omit [Fintype I] in
theorem hide_join (z : Bool) (c : Column) (s t : Set I) :
    hide z c s ⊔ hide z c t = hide z c (s ∩ t) := by
  apply Obs.ext
  intro x y
  simp only [hide,rel_sup,rel_read,funext_iff,block]
  constructor
  · rintro ⟨hs,ht⟩ ⟨i,hi⟩
    by_cases h : i ∈ s
    · exact ht ⟨i,fun he => hi ⟨h,he⟩⟩
    · exact hs ⟨i,h⟩
  · intro h
    exact ⟨fun i => h ⟨i.val,fun he => i.property he.1⟩,
      fun i => h ⟨i.val,fun he => i.property he.2⟩⟩

theorem value (z : Bool) (c : Column) (s : Set I) :
    H I (read (block z c s)) = (Fintype.card s : ℝ) * Real.log 2 := by
  have h : CQ.imageWeight (block z c s) = fun _ => 1 := by
    funext b
    apply if_pos
    refine ⟨fun _ _ i => if h : i ∈ s then b ⟨i,h⟩ else 0, ?_⟩
    funext i
    exact dif_pos i.property
  rw [H,CQ.stable_entropy (stable z c s),h]
  simp [CQ.count,Real.log_pow]

theorem conditional (z : Bool) (c : Column) (s : Set I) :
    condH (H I) (X z c) (hide z c s) = (Fintype.card s : ℝ) * Real.log 2 := by
  have e : X (I:=I) z c = read (block z c Set.univ) := by
    apply Obs.ext
    intro x y
    rw [X,rel_read,rel_read]
    exact ⟨fun h => funext fun i => congrFun h i.val,fun h => funext fun i => congrFun h ⟨i,trivial⟩⟩
  have l : hide z c s ≤ X z c := by
    intro x y h
    change x z c = y z c at h
    exact funext fun i => congrFun h i.val
  rw [condH,sup_eq_left.mpr l,e,value,hide,value,Fintype.card_compl_set,
    Fintype.card_setUniv,Nat.cast_sub (Fintype.card_le_of_injective
      (fun i : s => i.val) Subtype.val_injective)]
  ring

def stat (s : Set I) : ℝ :=
  ∑ z : Bool, ∑ c : Column, condH (H I) (X z c) (hide z c s)

theorem stat_emb {J : Type} [Fintype J] (f : J ↪ I) :
    stat (Set.range f) = 34 * Fintype.card J * Real.log 2 := by
  have aux (s : Set I) (e : J ≃ s) : stat s = 34 * Fintype.card J * Real.log 2 := by
    have h := Fintype.card_congr e
    simp only [stat,conditional,← h,Finset.sum_const,Finset.card_univ,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  exact aux _ (Equiv.ofInjective f f.injective)

abbrev Loading (n : ℕ) := (t : Fin n) × Fin (4^n * 4^t.val)
abbrev Returning (n : ℕ) := (t : Fin n) × Fin (16^t.val)
abbrev Family (n : ℕ) (E : Type) := Loading n ⊕ Returning n ⊕ E

def loader (n : ℕ) (E : Type) : Loading n ↪ Family n E :=
  ⟨Sum.inl, Sum.inl_injective⟩

def first (n : ℕ) (hn : 0 < n) (E : Type) : Fin (4^n) ↪ Family n E where
  toFun i := Sum.inl ⟨⟨0,hn⟩,Fin.cast (by simp) i⟩
  inj' := by
    intro i j e
    have h := eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2
    have eq := congrArg Fin.val h
    exact Fin.ext eq

def last (n : ℕ) (hn : 0 < n) (E : Type) : Fin 1 ↪ Family n E where
  toFun i := Sum.inr (Sum.inl ⟨⟨0,hn⟩,Fin.cast (by simp) i⟩)
  inj' := fun _ _ _ => Subsingleton.elim _ _

theorem loader_card (n : ℕ) :
    3 * Fintype.card (Loading n) + 4^n = 16^n := by
  have h : Fintype.card (Loading n) = ∑ t ∈ Finset.range n, loads n t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun t => 4^n * 4^t)]
    exact Finset.sum_congr rfl fun t ht => (if_pos (Finset.mem_range.mp ht)).symm
  rw [h,load_total]

variable (n : ℕ) (hn : 0 < n) (E : Type) [Fintype E]
def Z := stat (Set.range (first n hn E))
def C := stat (Set.range (last n hn E))
def B := 3 * stat (Set.range (loader n E))

theorem readings :
    0 < Z n hn E ∧ (4:ℝ)^n * C n hn E = Z n hn E ∧
    B n E = (4^n - 1) * Z n hn E := by
  have h : 3 * (Fintype.card (Loading n):ℝ) + 4^n = ((4:ℝ)^n)^2 := by
    rw [show ((4:ℝ)^n)^2 = 16^n by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    exact_mod_cast loader_card n
  simp only [Z,C,B,stat_emb,Fintype.card_fin,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity,by ring,?_⟩
  linarith only [congrArg (fun x : ℝ => x * Real.log 2) h]

theorem violation :
    (4^n:ℝ)^2 * C n hn E + B n E - 3*4^n*Z n hn E = -(4^n+1) * Z n hn E ∧
    (4^n:ℝ)^2 * C n hn E + B n E < 3*4^n*Z n hn E := by
  obtain ⟨z,c,b⟩ := readings n hn E
  exact ⟨witness_value c b,(strict_gap (by positivity) z c b).2⟩

end Amplify.Fixed.Frame
