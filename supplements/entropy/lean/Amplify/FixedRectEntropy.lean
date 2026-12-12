import Amplify.Correlation

/-! Shannon estimates for rectangular transitions. Source and destination
indices are separate, and each destination has its own evidence. All joins
are lattice joins of observations. No probability independence is assumed
outside the quantitative hypotheses. -/
noncomputable section
namespace Amplify.Fixed.Rect
open Finset

variable {L ι κ : Type} [SemilatticeSup L] [OrderBot L]
    {H : L → ℝ} {δ : ℝ} {m k l : ℕ}

theorem tc_subset (sh : Shannon H) (f : ι → L) {s t : Finset ι} (hst : s ⊆ t) :
    tc H s f ≤ tc H t f := by
  classical
  have aux (u : Finset ι) : tc H s f ≤ tc H (u ∪ s) f := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      rw [insert_union]
      by_cases h : i ∈ u ∪ s
      · rw [insert_eq_of_mem h]; exact ih
      refine ih.trans ?_
      unfold tc
      rw [sum_insert h,sup_insert]
      linarith only [sh.subadd (f i) ((u ∪ s).sup f)]
  simpa only [union_eq_left.mpr hst] using aux t

theorem tc_reindex [Fintype ι] [Fintype κ] (sh : Shannon H)
    {p : ι → κ} (hp : Function.Injective p) (f : κ → L) :
    tc H univ (f ∘ p) ≤ tc H univ f := by
  classical
  have h := tc_subset sh f (subset_univ (univ.image p))
  unfold tc at h ⊢
  rw [sum_image hp.injOn, sup_image] at h
  exact h

/-- Total correlation of columns is charged once to the correlations
within rows and once to the correlation between entire rows. -/
theorem column_tc (sh : Shannon H) (s : Finset ι) (t : Finset κ) (u : ι → κ → L) :
    tc H t (fun c => s.sup fun a => u a c) ≤
      (∑ a ∈ s, tc H t (u a)) + tc H s (fun a => t.sup (u a)) := by
  have col : (∑ c ∈ t, H (s.sup fun a => u a c)) ≤
      ∑ c ∈ t, ∑ a ∈ s, H (u a c) :=
    sum_le_sum (fun c _ => sub_nonneg.mp (sh.tc_nonneg s (fun a => u a c)))
  unfold tc
  rw [← Finset.sup_comm s t u, sum_sub_distrib]
  rw [sum_comm] at col
  linarith only [col]

theorem cond_join (sh : Shannon H) (s : Finset ι) (f : ι → L) (w : L) :
    condH H (s.sup f) w ≤ ∑ i ∈ s, condH H (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condH]
  | @insert i s hi ih =>
    rw [sup_insert,sum_insert hi]
    exact (sh.csub _ _ _).trans (add_le_add le_rfl ih)

theorem target_join (sh : Shannon H) (s : Finset ι) (y f : ι → L) :
    condH H (s.sup y) (s.sup f) ≤ ∑ i ∈ s, condH H (y i) (f i) :=
  (cond_join sh _ _ _).trans (sum_le_sum (fun _ hi => sh.cdecr (le_sup hi) _))

theorem source_join (sh : Shannon H) (s : Finset ι) (x e u : ι → L)
    (sub : ∀ i ∈ s, x i ≤ u i) :
    ∑ i ∈ s, condH H (x i) (e i) ≤
      condH H (s.sup x) (s.sup e) + tc H s u + ∑ i ∈ s, condH H (e i) (u i) := by
  have h := sh.tc_mono (f := fun i => x i ⊔ e i) (g := fun i => u i ⊔ e i)
    (s := s) (fun i hi => sup_le_sup (sub i hi) le_rfl)
  have h' := h.trans (sh.tc_grow s u e)
  have h0 := sh.tc_nonneg s e
  unfold tc at h' h0 ⊢
  rw [sup_pair] at h'
  unfold condH at h' ⊢
  rw [sum_sub_distrib (f := fun i => H (x i ⊔ e i))]
  linarith only [h',h0]

/-- A collection of at most n local readouts. Each readout is recovered
with conditional entropy at most δ from a subobservation of w. The
observation x is determined by the collected readouts. -/
def Reads (H : L → ℝ) (δ : ℝ) (n : ℕ) (x w : L) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (piece context : J → L),
    Fintype.card J ≤ n ∧ x ≤ univ.sup piece ∧
    ∀ j, context j ≤ w ∧ condH H (piece j) (context j) ≤ δ

theorem Reads.cost {n : ℕ} {x w : L} (h : Reads H δ n x w) (sh : Shannon H) (nn : 0 ≤ δ) :
    condH H x w ≤ (n:ℝ) * δ := by
  obtain ⟨J,fin,p,a,hn,hp,hw⟩ := h
  have hread : ∑ j, condH H (p j) w ≤ ((univ : Finset J).card:ℝ) * δ :=
    sum_bound (fun i _ => sh.charge (hw i).2 (hw i).1)
  rw [card_univ] at hread
  exact (sh.cincr hp w).trans ((cond_join sh _ _ _).trans (hread.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) nn)))

theorem Reads.one {x w u : L} (hu : u ≤ w) (he : condH H x u ≤ δ) :
    Reads H δ 1 x w := by
  exact ⟨Unit,inferInstance,fun _ => x,fun _ => u,by simp,
    le_sup (f:=fun _ : Unit => x) (mem_univ ()), fun _ => ⟨hu,he⟩⟩

theorem Reads.none {n : ℕ} {x w : L} (hx : x = ⊥) : Reads H δ n x w := by
  exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,
    hx ▸ bot_le,fun i => Empty.elim i⟩

/-- Old incoming-edge auxiliaries are shared by all slots. The next
collection contains at most one exposed mask per destination. The final
evidences are distinct and may use both earlier collections. -/
def Delivery (H : L → ℝ) (δ : ℝ) (m k : ℕ) (w : L) (f : Fin l → L) : Prop :=
  ∃ u v : L, Reads H δ (k*m) u w ∧ Reads H δ l v (u ⊔ w) ∧
    ∀ j, Reads H δ (3*m) (f j) (v ⊔ (u ⊔ w))

theorem Delivery.cost {w : L} {f : Fin l → L} (h : Delivery H δ m k w f)
    (sh : Shannon H) (nn : 0 ≤ δ) (hm : 1 ≤ m) :
    condH H (univ.sup f) w ≤ ((k:ℝ) + 4*l) * m * δ := by
  obtain ⟨u,v,hu,hv,hf⟩ := h
  have ha := hu.cost sh nn
  have hb := hv.cost sh nn
  have hc : condH H (univ.sup f) (v ⊔ (u ⊔ w)) ≤
      ((univ : Finset (Fin l)).card:ℝ) * ((↑(3*m) : ℝ) * δ) :=
    (cond_join sh _ _ _).trans (sum_bound (fun j _ => (hf j).cost sh nn))
  simp only [card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at ha hc
  have hl : (l:ℝ)*δ ≤ (l:ℝ)*m*δ := by
    apply mul_le_mul_of_nonneg_right _ nn
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hm)
  linarith only [ha,hb,hc,hl,sh.via (univ.sup f) u w,sh.via (univ.sup f) v (u ⊔ w)]

/-- Rectangular information transport for one placement. U contains the
whole source columns in the active interval, X their old head frames.
E and F are the source and destination evidence families. G is the
joint mask for this placement. A single joint decoder is required. -/
theorem placement (sh : Shannon H) (nn : 0 ≤ δ) (hm : 1 ≤ m)
    (X E U : Fin k → L) (Y F : Fin l → L) (G : L)
    (head : ∀ i, X i ≤ U i)
    (corr : tc H univ U ≤ 2 * m * δ)
    (old : ∀ i, Reads H δ (3*m) (E i) (U i))
    (mask : mi H G (univ.sup U) ≤ 4 * m * δ)
    (decode : condH H (univ.sup X) (univ.sup E ⊔ G ⊔ univ.sup Y) ≤ δ)
    (send : Delivery H δ m k (univ.sup E ⊔ G) F) :
    ∑ i, condH H (X i) (E i) ≤
      (∑ j, condH H (Y j) (F j)) + (7 + 7*(k:ℝ) + 4*l) * m * δ := by
  have src := source_join sh univ X E U (fun i _ => head i)
  have ev : ∑ i, condH H (E i) (U i) ≤
      ((univ : Finset (Fin k)).card:ℝ) * ((↑(3*m) : ℝ) * δ) :=
    sum_bound (fun i _ => (old i).cost sh nn)
  simp only [card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at ev
  have pair := (cond_join sh univ E (univ.sup U)).trans
    (sum_le_sum fun i hi => sh.cdecr (le_sup (f:=U) hi) (E i))
  have hcharge := sh.mask_cost (sup_mono_on (s:=univ) (fun i _ => head i)) G (univ.sup E)
  have hpass := sh.transmit (univ.sup X) (univ.sup Y) (univ.sup E) (univ.sup F) G
  have ht : δ ≤ (m:ℝ)*δ := le_mul_of_one_le_left nn (by exact_mod_cast hm)
  linarith only [src,ev,pair,hcharge,hpass,ht,corr,mask,decode,send.cost sh nn hm,
    target_join sh univ Y F]

end Amplify.Fixed.Rect
