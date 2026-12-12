import Amplify.UTBitCone

/-! One rational correction works simultaneously for all cones between
the common-bit cone and the ambient normalized hyperplane. -/
noncomputable section
namespace Amplify.U.CommonBit
open Classical Finset
variable {K : Type} [Fintype K]

theorem unit_ball (K : Type) [Fintype K] :
    ∃ a : Finset K → ℚ, ∀ z : Profile K, z ∅ = 0 → (∀ s, |z s| ≤ 1) →
      Hull (bits K) ((fun s => (a s:ℝ)) + z) := by
  obtain ⟨P,a,data⟩ := Select.geometry (rational (K:=K))
  obtain ⟨r,hr,ball⟩ := data.ball
  obtain ⟨n,hn⟩ := exists_nat_gt r⁻¹
  have hn' : 0 < (n:ℝ) := (inv_pos.mpr hr).trans hn
  have hnr : 1 ≤ r*(n:ℝ) := by
    simpa only [mul_inv_cancel₀ hr.ne'] using mul_le_mul_of_nonneg_left hn.le hr.le
  refine ⟨fun s => (n:ℚ) * a s,?_⟩
  intro z hz small
  have sub : Submodule.span ℝ (bits K) ≤ LinearMap.range (Select.proj P) := by
    apply Submodule.span_le.mpr
    exact fun y hy => ⟨y,data.fixed y hy⟩
  have mem := sub (span_iff.mpr hz)
  have b := ball ((n:ℝ)⁻¹ • z) (Submodule.smul_mem _ _ mem) (by
    intro s
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hn',inv_mul_le_iff₀ hn']
    exact (small s).trans (by rw [mul_comm]; exact hnr))
  have eq : (fun s => (((n:ℚ) * a s : ℚ):ℝ)) + z =
      (n:ℝ) • ((fun s => (a s:ℝ)) + (n:ℝ)⁻¹ • z) := by
    rw [smul_add,smul_inv_smul₀ hn'.ne']
    funext s
    simp
  rw [eq]
  exact .scale _ hn'.le b

def Corrects (a : Finset K → ℚ) (C : Set (Profile K)) : Prop :=
  ∀ h ∈ C, ∀ ε : ℝ, 0 < ε → ∀ z : Profile K, z ∅ = 0 →
    (∀ s, |z s - h s| ≤ ε) → z + ε • (fun s => (a s : ℝ)) ∈ C

theorem thickening (K : Type) [Fintype K] :
    ∃ a : Finset K → ℚ, ∀ C : Set (Profile K), Cone C → Corrects a C := by
  obtain ⟨a,ha⟩ := unit_ball K
  refine ⟨a,?_⟩
  intro C c h hh ε hε z hz small
  let y := ε⁻¹ • (z-h)
  have z0 : y ∅ = 0 := by simp [y,hz,c.normalized h hh]
  have z1 : ∀ s, |y s| ≤ 1 := by
    intro s
    simp only [y,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,abs_mul,abs_inv,abs_of_pos hε]
    rw [inv_mul_le_iff₀ hε,mul_one]
    exact small s
  have ok := c.add hh (c.scale hε.le (c.hull (ha y z0 z1)))
  have eq : h + ε • ((fun s => (a s:ℝ)) + y) = z + ε • (fun s => (a s:ℝ)) := by
    rw [smul_add,show ε • y = z-h from smul_inv_smul₀ hε.ne' (z-h)]
    abel
  rwa [eq] at ok

theorem simultaneous (K : Type) [Fintype K] :
    ∃ a : Finset K → ℚ, Corrects a (entropyCone K) ∧
      ∀ (k : Type) [Field k], Corrects a (rankCone K k) := by
  obtain ⟨a,b⟩ := thickening K
  exact ⟨a,b _ (entropy K),fun k _ => b _ (rank K k)⟩

end Amplify.U.CommonBit
