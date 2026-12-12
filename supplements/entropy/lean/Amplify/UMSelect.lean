import Amplify.UTGeometry
import Amplify.UMAbsorb

/-! A rational linear selector into the possibly nonclosed cone of the requested mark. No conditions on dimension or existence of a nonzero generator are required. -/
noncomputable section
namespace Amplify.U.Select
open Classical Finset
variable {J : Type}
variable {D : List (Letter J) → Prop} {i : ℕ} {P : J → J → ℚ} {a : J → ℚ} {L G : ℕ}

variable [Fintype J]

theorem selector (A : ℕ) (tag : Tagged D) (data : Data D i P a) :
    ∃ L G : ℕ, ∀ (δ : ℝ) (x : Input J), 0 ≤ δ →
      Tree.Near (fun b => b) D A δ x →
      (δ=0 → Hull (Tree.generators (fun b => b) D) x) →
      Hull (target D i) (out i P a L G δ x) := by
  obtain ⟨r,hr,ball⟩ := data.ball
  obtain ⟨L,hL,hl⟩ := choose_left i P hr
  obtain ⟨G,hg⟩ := choose_right A L P hr
  refine ⟨L,G,?_⟩
  intro δ x hδ hnear hzero
  rcases hδ.eq_or_lt with e|hp
  · subst δ
    exact select_exact tag data ball hr hL hl (hzero rfl)
  · obtain ⟨y,hy,hd⟩ := hnear δ hp
    exact select_perturb ball hr hg hp hd (select_exact tag data ball hr hL hl hy)

theorem selector_auto (A i : ℕ) (tag : Tagged D) :
    ∃ (P : J → J → ℚ) (a : J → ℚ) (L G : ℕ),
      (∀ (δ : ℝ) (x : Input J), 0 ≤ δ →
        Tree.Near (fun b => b) D A δ x →
        (δ=0 → Hull (Tree.generators (fun b => b) D) x) →
        Hull (target D i) (out i P a L G δ x)) ∧
      (∀ w, D w → word w (some none) = (mark i:ℝ) →
        out i P a L G 0 (word w) = decode (word w)) := by
  obtain ⟨P,a,data⟩ := geometry (target_rat (D:=D) (i:=i))
  obtain ⟨L,G,h⟩ := selector A tag data
  exact ⟨P,a,L,G,h,fun _ hw hi => out_word data tag hw hi⟩

theorem selector_approx (A i : ℕ) (tag : Tagged D) :
    ∃ (P : J → J → ℚ) (a : J → ℚ) (L G : ℕ),
      (∀ (δ F : ℝ) (x : Input J), 0 ≤ δ → 0 ≤ F →
        (∀ m t, Nonempty (Tree.Approx (fun b => b) D A δ F x m t)) →
        Hull (target D i) (out i P a L G δ x)) ∧
      (∀ w, D w → word w (some none) = (mark i:ℝ) →
        out i P a L G 0 (word w) = decode (word w)) := by
  obtain ⟨P,a,L,G,h,hw⟩ := selector_auto A i tag
  refine ⟨P,a,L,G,?_,hw⟩
  intro δ F x hd hf hs
  apply h δ x hd (Tree.near _ hd hf hs)
  intro e
  subst δ
  exact Tree.exact_of_zero _ hf hs

end Amplify.U.Select

