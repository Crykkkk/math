import Amplify.UCSigns

/-! A many-one reduction to actual encoded inequalities with an exactly
fixed sign pattern, including the signs after cancellation. -/
namespace Amplify.Fixed.Signs
open Finset CQ.Code.Curve

theorem clean_count {s : SetOfVars} (hs : s ≠ ∅) (p : Terms) :
    ((Raw.stripEmpty p).map List.toFinset).count s = (p.map List.toFinset).count s := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    by_cases h : r = []
    · subst r
      simp [Raw.stripEmpty,Ne.symm hs] at ih ⊢
      exact ih
    · rw [show Raw.stripEmpty (r::p) = r :: Raw.stripEmpty p from
        List.filter_cons_of_pos (decide_eq_true h)]
      simp [List.count_cons, ih]

theorem rep_count {s : SetOfVars} (hs : s ≠ ∅) (p : Terms) (n : ℕ) :
    ((rep n p).map List.toFinset).count s = n * (p.map List.toFinset).count s := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show rep (n+1) p = Raw.stripEmpty p ++ rep n p by
      simp [rep,List.replicate_succ],List.map_append,List.count_append,
      clean_count hs,ih,Nat.succ_mul,add_comm]

theorem input_coeff (A B Z : Form) (c : Program) {s : SetOfVars} (hs : s ≠ ∅) :
    weight (CQ.Code.Curve.input A B Z c).2 s = coefficient A B Z c s := by
  simp only [CQ.Code.Curve.input,coefficient,weight,mix,List.map_append,List.count_append,
    clean_count hs,rep_count hs]
  push_cast
  ring

theorem off_support (A B Z : Form) (c : Program) {s : SetOfVars}
    (hne : s ≠ ∅) (hs : s ∉ terms A B Z) : coefficient A B Z c s = 0 := by
  have h (r : Terms) (hr : ∀ l ∈ r, l ∈ allTerms A B Z) :
      (r.map List.toFinset).count s = 0 := by
    apply List.count_eq_zero.mpr
    intro hmem
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hmem
    exact hs (mem_erase.mpr ⟨hne,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨l,hr l hl,he⟩)⟩)
  unfold coefficient weight
  rw [h A.1, h A.2, h B.1, h B.2, h Z.1, h Z.2]
  · simp
  all_goals intro l hl; simp [allTerms,hl]

def WithSigns (V : List ℕ) (P N : Finset SetOfVars) (F : EncodedInequality) : Prop :=
  F.WellFormed ∧ F.1 = V ∧ ∀ s : SetOfVars, s ≠ ∅ →
    (0 < weight F.2 s ↔ s ∈ P) ∧ (weight F.2 s < 0 ↔ s ∈ N)

theorem exact_support (A B Z : Form) (c : Program) :
    WithSigns (header A B Z)
      ((terms A B Z).filter (fun s => 0 < coefficient A B Z c s))
      ((terms A B Z).filter (fun s => coefficient A B Z c s < 0)) (CQ.Code.Curve.input A B Z c) := by
  refine ⟨input_well _ _ _ _,rfl,fun s hs => ?_⟩
  rw [input_coeff _ _ _ _ hs]
  by_cases h : s ∈ terms A B Z
  · simp [h]
  · simp [h,off_support A B Z c hs h]

theorem reduction :
    ∃ (V : List ℕ) (P N : Finset SetOfVars) (g : Program → EncodedInequality),
      Primrec g ∧ ∀ c,
        WithSigns V P N (g c) ∧ ((g c).Valid ↔ Nonhalting c) ∧
          ((c.eval 0).Dom → (g c).BadUniform) := by
  obtain ⟨A,B,Z,f,P,N,hf,_,_,h⟩ := fixed_signs
  refine ⟨header A B Z,P,N,fun c => CQ.Code.Curve.input A B Z (f c),
    (input_primrec _ _ _).comp hf,fun c => ?_⟩
  obtain ⟨hv,hb,hp,hn⟩ := h c
  have sig := exact_support A B Z (f c)
  rw [hp,hn] at sig
  refine ⟨sig,?_,?_⟩
  · rw [← hv,valid_iff]
    constructor
    · intro he X fin μ v
      rw [← input_score]
      exact he _ _
    · intro he X fin μ v
      rw [input_score]
      exact he _ _
  · intro halt
    obtain ⟨X,fin,grp,v,lt,st⟩ := hb halt
    exact ⟨X,fin,grp,v,by rwa [input_score],st⟩

/-- The result applies to every extension of the promised decision problem
to all codes, with no restriction on malformed or off-promise inputs. -/
theorem promised_hardness :
    ∃ (V : List ℕ) (P N : Finset SetOfVars),
      ∀ D : EncodedInequality → Prop,
        (∀ F, WithSigns V P N F → (D F ↔ F.Valid)) → CoREHard D := by
  obtain ⟨V,P,N,g,hg,h⟩ := reduction
  refine ⟨V,P,N,fun D hD => ?_⟩
  exact ReductionCertificate.hardness hg fun c => (hD _ (h c).1).trans (h c).2.1

end Amplify.Fixed.Signs
