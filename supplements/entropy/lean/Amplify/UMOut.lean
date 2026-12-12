import Amplify.UMData
import Amplify.UMTag

/-! The rational selector is jointly linear in the defect and all decoded coordinates. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type}
variable {D : List (Letter J) → Prop} {i : ℕ} {P : J → J → ℚ} {a : J → ℚ} {L G : ℕ}

theorem xi_rat (w : List (Letter J)) (j : Option (Option J)) :
    ∃ q : ℚ, (q:ℝ) = Tree.xi (fun b : Letter J => b) w j := by
  induction w with
  | nil => exact ⟨0,by simp [Tree.xi]⟩
  | cons b w ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨(q + if b j then 1 else 0)/2,?_⟩
    rw [Tree.xi]
    split <;> push_cast <;> rw [hq]

theorem target_rat : ∀ y ∈ target D i, ∃ x : J → ℚ, (fun j => (x j : ℝ)) = y := by
  rintro _ ⟨w,_,_,rfl⟩
  choose q hq using xi_rat w
  refine ⟨fun j => 2 * q (some (some j)) - 1, ?_⟩
  funext j
  simp [decode,word,Tree.ray,hq]

theorem score_zero (tag : Tagged D) {w : List (Letter J)} (hw : D w)
    (hi : word w (some none) = (mark i:ℝ)) : score i (word w) = 0 := by
  obtain ⟨n,h₁,h₂⟩ := tag w hw
  rw [score_word h₁ h₂,← h₁,hi,sub_self,zero_pow (by decide)]

variable [Fintype J]

abbrev Data (D : List (Letter J) → Prop) (i : ℕ) (P : J → J → ℚ) (a : J → ℚ) :=
  Geometry (target D i) P a

def out (i : ℕ) (P : J → J → ℚ) (a : J → ℚ) (L G : ℕ)
    (δ : ℝ) (x : Input J) : J → ℝ :=
  proj P (decode x) + ((L:ℝ) * score i x + (G:ℝ) * δ) • (fun j => (a j : ℝ))

theorem out_apply (δ : ℝ) (x : Input J) (j : J) :
    out i P a L G δ x j =
    (∑ k, (P j k:ℝ) * (2 * x (some (some (some k))) - x none)) +
    ((L:ℝ) * (x (some (some none)) - 2*(mark i:ℝ)*x (some none) +
        (mark i:ℝ)^2 * x none) + (G:ℝ)*δ) * (a j:ℝ) := rfl

theorem out_zero : out i P a L G 0 0 = 0 := by
  have he : decode (0 : Input J) = 0 := by funext j; simp [decode]
  simp [out,score,he]

theorem out_add (δ ε : ℝ) (x y : Input J) :
    out i P a L G (δ + ε) (x+y) = out i P a L G δ x + out i P a L G ε y := by
  have hd : decode (x+y) = decode x + decode y := by funext j; simp [decode]; ring
  have hs : score i (x+y) = score i x + score i y := by simp [score]; ring
  simp only [out,hd,hs,map_add,mul_add,add_smul]
  abel

theorem out_smul (c δ : ℝ) (x : Input J) :
    out i P a L G (c*δ) (c • x) = c • out i P a L G δ x := by
  have hd : decode (c • x) = c • decode x := by
    funext j
    simp [decode]
    ring
  have hs : score i (c • x) = c * score i x := by simp [score]; ring
  simp only [out,hd,hs,map_smul,smul_add,smul_smul]
  congr 2
  ring

theorem out_word (data : Data D i P a) (tag : Tagged D) {w : List (Letter J)}
    (hw : D w) (hi : word w (some none) = (mark i:ℝ)) :
    out i P a L G 0 (word w) = decode (word w) := by
  have hf := data.fixed (decode (word w)) ⟨w,hw,hi,rfl⟩
  simp [out,hf,score_zero tag hw hi]

end Amplify.U.Select

