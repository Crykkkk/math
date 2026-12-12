import Amplify.FixImplTest

/-! Finite signed lists for arbitrary fixed families of tests. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Finset Classical CQ.Code
variable {K : Type} [Fintype K]

def label (K : Type) [Fintype K] (k : K) := ((Fintype.equivFin K) k).val

theorem inj : Function.Injective (label K) :=
  Fin.val_injective.comp (Fintype.equivFin K).injective

instance : Finite (Test K) := by
  let P := (Finset K × Finset K)
  let f : (P ⊕ P) ⊕ (Fin 17 → Finset K) → Test K
    | .inl (.inl (x,y)) => .fd x y
    | .inl (.inr (x,y)) => .mi x y
    | .inr x => .tc x
  apply Finite.of_surjective f
  rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x⟩)
  · exact ⟨.inl (.inl (x,y)), rfl⟩
  · exact ⟨.inl (.inr (x,y)), rfl⟩
  · exact ⟨.inr x, rfl⟩

abbrev Expr (K : Type) := (X : Type) → [Fintype X] → Law X → (K → Obs X) → ℝ

def Writes (E : Expr K) : Prop :=
  ∃ P : Curve.Form, ∀ {X : Type} [Fintype X] (μ : Law X) (w : ℕ → Obs X),
    Curve.form P μ w = E X μ (w ∘ label K)

theorem atom (s : Finset K) : Writes (fun _ _ μ v => μ.H (s.sup v)) := by
  refine ⟨([(s.image (label K)).toList],[]),?_⟩
  intro X i μ w
  simp [Curve.form,score,linval,part,sup_image]

variable {E D : Expr K}

theorem Writes.add (he : Writes E) (hd : Writes D) :
    Writes (fun X _ μ v => E X μ v + D X μ v) := by
  obtain ⟨P,hP⟩ := he
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨(P.1 ++ Q.1,P.2 ++ Q.2),?_⟩
  intro X i μ w
  dsimp only
  rw [← hP,← hQ]
  simp only [Curve.form,score,linval,List.map_append,Compiler.part_append]
  ring

theorem Writes.sub (he : Writes E) (hd : Writes D) :
    Writes (fun X _ μ v => E X μ v - D X μ v) := by
  obtain ⟨P,hP⟩ := he
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨(P.1 ++ Q.2,P.2 ++ Q.1),?_⟩
  intro X i μ w
  dsimp only
  rw [← hP,← hQ]
  simp only [Curve.form,score,linval,List.map_append,Compiler.part_append]
  ring

theorem Writes.scale (n : ℕ) (he : Writes E) :
    Writes (fun X _ μ v => (n : ℝ) * E X μ v) := by
  obtain ⟨P,hP⟩ := he
  refine ⟨(Curve.rep n P.1, Curve.rep n P.2),?_⟩
  intro X i μ w
  dsimp only
  rw [← hP]
  simp only [Curve.form,score,linval,Curve.rep_value,mul_sub]

theorem write_sum {I : Type} (s : Finset I) (g : I → Expr K)
    (h : ∀ i, Writes (g i)) :
    Writes (fun X _ μ v => ∑ i ∈ s, g i X μ v) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨([],[]),?_⟩
    intro X i μ w
    simp [Curve.form,score,linval,part]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem write_test (t : Test K) :
    Writes (fun _ _ μ v => Test.val μ.H v t) := by
  cases t with
  | fd x y =>
    simpa only [Test.val,condH,sup_union] using (atom (x ∪ y)).sub (atom y)
  | mi x y =>
    simpa only [Test.val,mi,sup_union] using ((atom x).add (atom y)).sub (atom (x ∪ y))
  | tc x =>
    have h := write_sum univ (fun i _ _ μ v => μ.H ((x i).sup v)) (fun i => atom (x i))
    simpa only [Test.val,tc,sup_biUnion] using h.sub (atom (univ.biUnion x))

theorem write_stat (s : Bool → Fin 17 → Test K) (z : Bool) :
    Writes (fun _ _ μ v => stat μ.H v s z) :=
  write_sum univ (fun i _ _ μ v => Test.val μ.H v (s z i)) (fun i => write_test (s z i))

theorem write_both (s : Bool → Fin 17 → Test K) :
    Writes (fun _ _ μ v => stat μ.H v s false + stat μ.H v s true) :=
  (write_stat s false).add (write_stat s true)

omit [Fintype K] in
theorem test_nn {X : Type} [Fintype X] (μ : Law X) (v : K → Obs X) (t : Test K) :
    0 ≤ Test.val μ.H v t := by
  cases t with
  | fd => exact μ.shannon.condH_nonneg _ _
  | mi => exact μ.shannon.mi_nonneg _ _
  | tc => exact μ.shannon.tc_nonneg _ _


theorem extend {X : Type} [AddCommGroup X] (v : K → Obs X)
    (h : ∀ i, Model.Stable (v i)) :
    ∃ w : ℕ → Obs X, (∀ i, Model.Stable (w i)) ∧ w ∘ label K = v := by
  let w := Function.extend (label K) v (fun _ => ⊥)
  have e (i : K) : w (label K i) = v i := inj.extend_apply _ _ _
  refine ⟨w,?_,funext e⟩
  intro n
  by_cases b : ∃ a, label K a = n
  · obtain ⟨a,rfl⟩ := b
    rw [e]
    exact h _
  · rw [show w n = ⊥ from Function.extend_apply' _ _ _ b]
    intro x y d
    simp [Obs.rel_bot]

theorem compile (b : Test K → Prop) (zs cs ds : Bool → Fin 17 → Test K) :
    ∃ P B Z : Curve.Form,
      (∀ {X : Type} [Fintype X] (μ : Law X) (w : ℕ → Obs X),
        ∃ (v : K → Obs X) (δ : ℝ),
          (∀ t, b t → Test.val μ.H v t ≤ δ) ∧
          Curve.form P μ w = stat μ.H v cs false + stat μ.H v cs true + 6*(4096*δ) ∧
          Curve.form B μ w = 3*(stat μ.H v ds false + stat μ.H v ds true) ∧
          Curve.form Z μ w = stat μ.H v zs false + stat μ.H v zs true) ∧
      (∀ {X : Type} [Fintype X] [AddCommGroup X] (v : K → Obs X),
        (∀ i, Model.Stable (v i)) → (∀ t, b t → Test.val (Law.uniform X).H v t ≤ 0) →
        ∃ w : ℕ → Obs X, (∀ i, Model.Stable (w i)) ∧
          Curve.form P (Law.uniform X) w = stat (Law.uniform X).H v cs false +
            stat (Law.uniform X).H v cs true ∧
          Curve.form B (Law.uniform X) w = 3*(stat (Law.uniform X).H v ds false +
            stat (Law.uniform X).H v ds true) ∧
          Curve.form Z (Law.uniform X) w = stat (Law.uniform X).H v zs false +
            stat (Law.uniform X).H v zs true) := by
  let S := (Set.toFinite {t | b t}).toFinset
  have mem (t) : t ∈ S ↔ b t := Set.Finite.mem_toFinset _
  have h := write_sum S (fun t _ _ μ v => Test.val μ.H v t) (fun t => write_test t)
  obtain ⟨P,hP⟩ := (write_both cs).add ((h.scale 4096).scale 6)
  obtain ⟨B,hB⟩ := (write_both ds).scale 3
  obtain ⟨Z,hZ⟩ := write_both zs
  refine ⟨P,B,Z,?_,?_⟩
  · intro X i μ w
    refine ⟨w ∘ label K, ∑ t ∈ S, Test.val μ.H (w ∘ label K) t, ?_, ?_, ?_,hZ μ w⟩
    · intro t ht
      exact single_le_sum (fun j _ => test_nn _ _ j) ((mem t).mpr ht)
    · simpa only [Nat.cast_ofNat] using hP μ w
    · simpa only [Nat.cast_ofNat] using hB μ w
  · intro X i g v hs hb
    obtain ⟨w,hw,e⟩ := extend v hs
    have z : ∑ t ∈ S, Test.val (Law.uniform X).H v t = 0 :=
      sum_eq_zero (fun t ht => le_antisymm (hb t ((mem t).mp ht)) (test_nn _ _ _))
    refine ⟨w,hw,?_,?_,?_⟩
    · simpa only [e,z,mul_zero,add_zero] using hP (Law.uniform X) w
    · simpa only [e,Nat.cast_ofNat] using hB (Law.uniform X) w
    · simpa only [e] using hZ (Law.uniform X) w

end Amplify.Fixed.Impl
