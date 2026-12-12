import Amplify.ULemma3

/-! Passing from positive witnesses on generators to literal equality
of images. In fact zero-defect inputs already suffice for surjectivity. -/
noncomputable section
namespace Amplify.U
open Classical

variable {J K : Type} [Fintype K] {S T : Set (J → ℝ)}
    {cost : Form K} {rows : J → Form K}

theorem imageAt_zero (m : J → Form K) : imageAt m 0 = 0 :=
  funext fun j => eval_on_zero (m j)
theorem imageAt_add (m : J → Form K) (g h : Profile K) :
    imageAt m (g+h) = imageAt m g + imageAt m h :=
  funext fun j => eval_on_add (m j) g h
theorem imageAt_smul (m : J → Form K) (c : ℝ) (h : Profile K) :
    imageAt m (c • h) = c • imageAt m h :=
  funext fun j => eval_on_smul (m j) c h
theorem continuous_imageAt (m : J → Form K) : Continuous (imageAt m) :=
  continuous_pi fun j => continuous_eval (m j)

theorem Lift.pull {P : Set (Profile K)} {x : J → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Lift P cost rows (c • x)) : Lift P cost rows x := by
  obtain ⟨g,hg,h0,a,ha,e⟩ := h
  exact ⟨g,hg,h0,a*c,mul_pos ha hc,by rw [e,smul_smul]⟩

theorem Lift.mono {P R : Set (Profile K)} {x : J → ℝ}
    (h : Lift P cost rows x) (sub : P ⊆ R) : Lift R cost rows x := by
  obtain ⟨g,hg,p⟩ := h
  exact ⟨g,sub hg,p⟩

theorem lift_hull {P : Set (Profile K)} (ok : ∀ x ∈ S, Lift P cost rows x)
    {y} (h : Hull S y) : ∃ g ∈ closedCone P, eval cost g = 0 ∧ imageAt rows g = y := by
  induction h with
  | zero => exact ⟨0,closedCone.zero _,eval_on_zero _,imageAt_zero _⟩
  | basic h =>
    obtain ⟨g,hg,e,a,ha,t⟩ := ok _ h
    refine ⟨a⁻¹ • g,closedCone.scale (inv_pos.mpr ha).le (closedCone.basic hg),?_,?_⟩
    · rw [eval_on_smul,e,mul_zero]
    · rw [imageAt_smul,t,inv_smul_smul₀ ha.ne']
  | add _ _ u v =>
    obtain ⟨g,hg,e,rfl⟩ := u
    obtain ⟨f,hf,b,rfl⟩ := v
    exact ⟨g+f,closedCone.add hg hf,by rw [eval_on_add,e,b,add_zero],imageAt_add _ _ _⟩
  | scale c hc _ u =>
    obtain ⟨g,hg,e,rfl⟩ := u
    exact ⟨c • g,closedCone.scale hc hg,by rw [eval_on_smul,e,mul_zero],imageAt_smul _ _ _⟩

structure Represents (S : Set (J → ℝ)) (cost : Form K) (rows : J → Form K) : Prop where
  upper : ∀ g ∈ admissible K, Hull S (imageAt rows g)
  binary : ∀ x ∈ S, Lift (binaryRaw K) cost rows x
  ranks : ∀ x ∈ S, ∀ (k : Type) [Field k], Lift (rankRaw K k) cost rows x

namespace Represents
variable (r : Represents S cost rows)
include r

theorem retarget (e : Hull S = Hull T)
    (ray : ∀ x ∈ T, ∃ y ∈ S, ∃ c : ℝ, 0 < c ∧ y = c • x) : Represents T cost rows where
  upper g hg := by rw [← e]; exact r.upper g hg
  binary x hx := by
    obtain ⟨_,hy,_,hc,rfl⟩ := ray x hx
    exact Lift.pull hc (r.binary _ hy)
  ranks x hx k _ := by
    obtain ⟨_,hy,_,hc,rfl⟩ := ray x hx
    exact Lift.pull hc (r.ranks _ hy k)

theorem entropy_image :
    imageAt rows '' entropyCone K = {y | Hull S y} := by
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact r.upper g (.inl hg)
  · intro h
    obtain ⟨g,hg,_,e⟩ := lift_hull (fun _ hx => (r.binary _ hx).mono binary_entropy) h
    exact ⟨g,hg,e⟩

theorem rank_image (k : Type) [Field k] :
    imageAt rows '' rankCone K k = {y | Hull S y} := by
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact r.upper g (.inr ⟨k,inferInstance,hg⟩)
  · intro h
    obtain ⟨g,hg,_,e⟩ := lift_hull (fun x hx => r.ranks x hx k) h
    exact ⟨g,hg,e⟩

theorem simultaneous :
    imageAt rows '' entropyCone K = {y | Hull S y} ∧
    (∀ (k : Type) [Field k], imageAt rows '' rankCone K k = {y | Hull S y}) ∧
    (∀ x ∈ S, Lift (binaryRaw K) cost rows x ∧
      ∀ (k : Type) [Field k], Lift (rankRaw K k) cost rows x) :=
  ⟨r.entropy_image,r.rank_image,fun x hx => ⟨r.binary x hx,r.ranks x hx⟩⟩

end Represents
end Amplify.U
