import Amplify.UTBitBasis
import Amplify.UDomains

/-! Binary uniform source and one-dimensional row model for each common
bit, together with the cone assumptions used for rational approximation. -/
noncomputable section
namespace Amplify.U.CommonBit
open Classical Finset Rank.Tree
variable {K : Type}

def rows (k : Type) [Field k] (t : Finset K) (a : K) : Row k k := if a ∈ t then ⊤ else ⊥

theorem row_sup (k : Type) [Field k] (s t : Finset K) :
    s.sup (rows k t) = if Disjoint s t then ⊥ else ⊤ := by
  split
  next h =>
    apply (Finset.sup_eq_bot_iff _ _).mpr
    exact fun i hi => if_neg (disjoint_left.mp h hi)
  next h =>
    obtain ⟨i,hi,e⟩ := not_disjoint_iff.mp h
    apply top_unique
    exact (le_of_eq (show ⊤ = rows k t i from (if_pos e).symm)).trans (le_sup hi)

theorem rank_profile (k : Type) [Field k] (t : Finset K) :
    profile Rank.H (rows k t) = bit t := by
  funext s
  rw [profile,row_sup,bit]
  split <;> simp [Rank.H,Subspace.dual_finrank_eq]

theorem rank_raw (k : Type) [Field k] (t : Finset K) : bit t ∈ rankRaw K k :=
  ⟨Module.Dual k k,inferInstance,inferInstance,inferInstance,rows k t,(rank_profile k t).symm⟩

theorem binary_profile (t : Finset K) :
    profile (Law.uniform (ZMod 2)).H (BinaryRow.obs ∘ rows (ZMod 2) t) =
      Real.log 2 • bit t := by
  funext s
  rw [profile,BinaryRow.binary,Pi.smul_apply,smul_eq_mul,mul_comm]
  exact congrArg (Real.log 2 * ·) (congrFun (rank_profile (ZMod 2) t) s)

theorem entropy_raw (t : Finset K) : Real.log 2 • bit t ∈ entropyRaw K :=
  ⟨ZMod 2,inferInstance,Law.uniform (ZMod 2),_,(binary_profile t).symm⟩

theorem entropy_bit (t : Finset K) : bit t ∈ entropyCone K := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have p := closedCone.scale (inv_pos.mpr h).le (closedCone.basic (entropy_raw t))
  rwa [inv_smul_smul₀ h.ne'] at p

structure Cone (C : Set (Profile K)) : Prop where
  bits_mem : ∀ t, bit t ∈ C
  normalized : ∀ h ∈ C, h ∅ = 0
  add : ∀ {x y}, x ∈ C → y ∈ C → x+y ∈ C
  scale : ∀ {c : ℝ} {x}, 0 ≤ c → x ∈ C → c • x ∈ C

theorem Cone.of_closedCone {S : Set (Profile K)} (base : ∀ t, bit t ∈ closedCone S)
    (hs : ∀ h ∈ S, h ∅ = 0) : Cone (closedCone S) := by
  refine ⟨base,?_,fun hx hy => closedCone.add hx hy,fun hc hx => closedCone.scale hc hx⟩
  intro h hh
  refine closure_minimal (s:={v | Hull S v}) (t:={v | v ∅ = 0}) ?_
    (isClosed_eq (continuous_apply _) continuous_const) hh
  intro v hv
  change Hull S v at hv
  change v ∅ = 0
  induction hv with
  | zero => rfl
  | basic e => exact hs _ e
  | add _ _ hx hy => simp [hx,hy]
  | scale _ _ _ hx => simp [hx]

theorem entropy (K : Type) : Cone (entropyCone K) := by
  apply Cone.of_closedCone entropy_bit
  rintro _ ⟨X,_,μ,v,rfl⟩
  simp [profile]

theorem rank (K k : Type) [Field k] : Cone (rankCone K k) := by
  apply Cone.of_closedCone (fun t => closedCone.basic (rank_raw k t))
  rintro _ ⟨V,_,_,_,v,rfl⟩
  simp [profile,Rank.H]

theorem Cone.hull {C : Set (Profile K)} (c : Cone C) {x} (h : Hull (bits K) x) : x ∈ C := by
  induction h with
  | zero => simpa using c.scale (le_refl (0:ℝ)) (c.bits_mem ∅)
  | basic e =>
    obtain ⟨t,rfl⟩ := e
    exact c.bits_mem t
  | add _ _ hx hy => exact c.add hx hy
  | scale _ hc _ hx => exact c.scale hc hx

end Amplify.U.CommonBit
