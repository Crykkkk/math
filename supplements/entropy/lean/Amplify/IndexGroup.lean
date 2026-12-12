import Amplify.IndexPack
import Amplify.CQNegative

/-! Translation-invariance supplies exact finite payload indices, including
the multiplicative threshold needed by the unicast code. -/
noncomputable section
namespace Amplify.Index
open Classical CQ

variable {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]

theorem count_filter (p : X → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ x, if p x then 1 else 0 := by
  simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) p Finset.univ).symm

theorem img_count [DecidableEq X] (f : Ω → X) :
    (Finset.univ.image f).card = count (imageWeight f) := by
  have h : Finset.univ.image f = (Finset.univ.filter fun x => ∃ z, f z = x) := by
    ext; simp
  rw [h]
  refine (count_filter (fun x => ∃ z, f z = x)).trans ?_
  exact Finset.sum_congr rfl fun x _ => by by_cases h : ∃ z, f z = x <;> simp [imageWeight,h]

def fiber (f : Ω → X) (p : X → Y) (y : Y) :=
  Finset.univ.filter fun x => p x = y ∧ ∃ z, f z = x

omit [Fintype Y] in
theorem fiber_count (f : Ω → X) (p : X → Y) (y : Y) :
    (fiber f p y).card = margin p (imageWeight f) y := by
  unfold fiber margin imageWeight
  refine (count_filter (fun x => p x = y ∧ ∃ z, f z = x)).trans ?_
  exact Finset.sum_congr rfl fun x _ => by by_cases h : p x = y <;> simp [h]

variable [AddCommGroup Ω]

theorem payload {f : Ω → X} {p : X → Y} (hf : Stable f) (hp : Stable (p ∘ f)) :
    ∃ d : ℕ, 0 < d ∧
      Real.log d = (Law.uniform Ω).H (Obs.read f) - (Law.uniform Ω).H (Obs.read (p ∘ f)) ∧
      ∃ e : Ω → Fin d, ∀ a b, e a = e b → p (f a) = p (f b) → f a = f b := by
  let d := margin p (imageWeight f) (p (f 0))
  have hd : 0 < d := margin_pos p (imageWeight f) (x := f 0) (by simp)
  refine ⟨d,hd,?_,?_⟩
  · have a : (count (imageWeight f):ℝ) ≠ 0 := (Nat.cast_pos.mpr (image_count_pos f)).ne'
    have b : (count (imageWeight (p ∘ f)):ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (image_count_pos (p ∘ f))).ne'
    unfold d
    rw [stable_margin hf hp, stable_entropy hf,stable_entropy hp,← div_eq_mul_inv,
      Real.log_div a b]
  · have e (y : Y) : ∃ g : X → Fin d,
        ∀ x ∈ fiber f p y, ∀ z ∈ fiber f p y, g x = g z → x = z := by
      by_cases h : ∃ a, p (f a) = y
      · obtain ⟨a,rfl⟩ := h
        have he : (fiber f p (p (f a))).card = d := by
          rw [fiber_count]
          apply Nat.cast_injective (R := ℝ)
          unfold d
          rw [stable_margin hf hp,stable_margin hf hp]
        let b := Finset.equivFinOfCardEq he
        refine ⟨fun x => if hx : x ∈ fiber f p (p (f a)) then b ⟨x,hx⟩ else ⟨0,hd⟩,?_⟩
        intro x hx z hz eq
        simp only [dif_pos hx,dif_pos hz] at eq
        exact congrArg Subtype.val (b.injective eq)
      · refine ⟨fun _ => ⟨0,hd⟩,?_⟩
        intro x hx
        obtain ⟨_,eq,a,rfl⟩ := Finset.mem_filter.mp hx
        exact False.elim (h ⟨a,eq⟩)
    choose g hg using e
    refine ⟨fun a => g (p (f a)) (f a),?_⟩
    intro a b eq same
    simp only [same] at eq
    exact hg _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same,a,rfl⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,b,rfl⟩) eq


namespace Costs
variable {I J : Type} [Fintype J] {k : ℕ} (C : Costs I J k)
variable (v : I → Obs Ω) (hr : ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y)
include hr

theorem one_payload (j : J) :
    ∃ d : ℕ, 0 < d ∧ Real.log d =
      condH (Law.uniform Ω).H ((C.want j).sup v) ((C.given j).sup v) ∧
      ∃ e : Ω → Fin d, ∀ a b, e a = e b →
        (∀ i ∈ C.given j, encode v a i = encode v b i) →
        ∀ i ∈ C.want j, encode v a i = encode v b i := by
  let f := fun x => (proj (C.given j) (encode v x),proj (C.want j) (encode v x))
  have a := stable_proj v hr (C.given j)
  have b := stable_proj v hr (C.want j)
  have s : Stable f := by
    intro x y z
    exact Prod.mk.injEq _ _ _ _ |>.to_iff |>.trans
      ((and_congr (a x y z) (b x y z)).trans (Prod.mk.injEq _ _ _ _ |>.to_iff).symm)
  obtain ⟨d,dp,h,e,r⟩ := payload (f := f) (p := Prod.fst) s a
  refine ⟨d,dp,?_,e,?_⟩
  · have pair : Obs.read f = ((C.want j).sup v ⊔ (C.given j).sup v) := by
      rw [← read_encode,← read_encode]
      apply Obs.ext
      intro x y
      simp [f,and_comm]
    have left : Obs.read (Prod.fst ∘ f) = (C.given j).sup v := read_encode v _
    rw [pair,left] at h
    exact h
  · intro x y h t i hi
    exact congrFun (congrArg Prod.snd (r x y h (funext fun i => t i i.property))) ⟨i,hi⟩

variable [Fintype I]

theorem group_saving {r : ℕ} (ar : r * (k+1) = Fintype.card J * (k+2))
    (pos : 0 < C.val (Law.uniform Ω).H v) :
    Saves C.net (r + k * Fintype.card (Original I J k)) := by
  choose d hd using C.one_payload v hr
  choose f hf using fun j => (hd j).2.2
  let S := Finset.univ.image (encode v)
  have ep (x : ↥S) : ∃ a, encode v a = x.val :=
    by obtain ⟨a,_,ha⟩ := Finset.mem_image.mp x.property; exact ⟨a,ha⟩
  choose b hb using ep
  let T : C.Tags ↥S (Ω → Prop) := {
    x := fun u => u.val
    inj := fun _ _ h => Subtype.ext h
    d := d
    dp := fun j => (hd j).1
    label := fun j u => f j (b u)
    read := by
      intro j x y g a
      have out := hf j (b x) (b y) g (by rw [hb,hb]; exact a)
      rw [hb,hb] at out
      exact out }
  apply T.saves ar
  change ∏ j, d j < Fintype.card ↥S ^ (k+1)
  have se : (Law.uniform Ω).H (Finset.univ.sup v) = Real.log (Fintype.card ↥S) := by
    rw [Fintype.card_coe]
    have obs : Finset.univ.sup v = Obs.read (encode v) := by
      apply Obs.ext
      intro x y
      simp [rel_fin_sup,encode_eq]
    rw [obs,stable_entropy (stable_encode v hr)]
    exact congrArg (fun n : ℕ => Real.log n) (img_count (encode v)).symm
  have ss : 0 < Fintype.card ↥S := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have ds : 0 < ∏ j, d j := Finset.prod_pos fun j _ => (hd j).1
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Nat.cast_prod,Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hd i).1).ne'),
    Nat.cast_pow, Real.log_pow,Nat.cast_add,Nat.cast_one,← se]
  simp only [fun j => (hd j).2.1]
  exact sub_pos.mp pos

end Costs
end Amplify.Index
