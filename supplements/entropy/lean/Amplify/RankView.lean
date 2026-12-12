import Amplify.RankTree

/-! A model in the dual of the six-frame space. Every variable is the
annihilator of the kernel of an explicit linear map. -/
noncomputable section
namespace Amplify.Rank.Tree
open Classical Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Row (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Submodule K (Dual K V)

def rel (a : Row K V) (x y : V) := x-y ∈ a.dualCoannihilator

@[simp] theorem rel_sup (a b : Row K V) (x y : V) :
    rel (a ⊔ b) x y ↔ rel a x y ∧ rel b x y := by
  rw [rel,Submodule.dualCoannihilator_sup_eq]
  rfl

theorem le_def [FiniteDimensional K V] {a b : Row K V} :
    a ≤ b ↔ ∀ ⦃x y⦄, rel b x y → rel a x y := by
  refine ⟨fun h => fun {_ _} e => Submodule.dualCoannihilator_anti h e,?_⟩
  intro h
  have e : b.dualCoannihilator ≤ a.dualCoannihilator := by
    intro x hx
    simpa [rel] using (h (x:=x) (y:=0) (by simpa [rel] using hx))
  simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using
    Submodule.dualAnnihilator_anti e

theorem zero_mi [FiniteDimensional K V] {a b : Row K V}
    (fill : ∀ y, ∃ d, rel a d y ∧ rel b d 0) :
    mi H a b = 0 := by
  have e : a ⊓ b = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro φ ⟨ha,hb⟩
    apply LinearMap.ext
    intro y
    obtain ⟨d,hd,hz⟩ := fill y
    have x := (Submodule.mem_dualCoannihilator _).mp hd φ ha
    have w := (Submodule.mem_dualCoannihilator _).mp hz φ hb
    simp only [map_sub,sub_zero,sub_eq_zero] at x w
    exact x.symm.trans w
  rw [mi,← modular,e,shannon.empty,add_zero,sub_self]

theorem fd [FiniteDimensional K V] {a b : Row K V}
    (det : ∀ ⦃x y⦄, rel b x y → rel a x y) : condH H a b ≤ 0 := by
  rw [condH, sup_eq_right.mpr (le_def.mpr det), sub_self]
variable {Q A : Type} {τ : Tape K Q A}
abbrev Layer (τ : Tape K Q A) := Col → Vec τ
abbrev Sample (τ : Tape K Q A) := Bool → Layer τ

def donors (c : Col) (u : Layer τ) : Pair τ :=
  fun j => if j then u (second c) else u (first c)

omit [Field K] in
@[simp] theorem donors_false (c : Col) (u : Layer τ) :
    donors c u false = u (first c) := rfl
omit [Field K] in
@[simp] theorem donors_true (c : Col) (u : Layer τ) :
    donors c u true = u (second c) := rfl

@[simp] theorem donors_sub (c : Col) (u v : Layer τ) :
    donors c (u-v) = donors c u - donors c v := by
  funext j; cases j <;> rfl

@[simp] theorem donors_zero (c : Col) : donors (τ := τ) c 0 = 0 := by
  funext j; cases j <;> rfl

def localVal (M : Machine Q A) (u : Layer τ) : SiteKey Q A → Vec τ
  | .frame c => u c
  | .state c q => hide (State τ q) (u c)
  | .digit c i b => hide (Digit τ i b) (u c)
  | .aux c i => hide (Tail i) (u c)
  | .w r c =>
    match M.action r with
    | none => 0
    | some a => u c - D (!a.s) (T (donors c u))
  | .p r c i =>
    match M.action r with
    | none => 0
    | some a => u c - F r a i (donors c u)

def jointVal (u v : Layer τ) : EdgeKey Q A → Vec τ
  | .d c i => v c - D i (u c)
  | .t _ c => v c - T (donors c u)

def value (M : Machine Q A) (l : Label Q A) (x : Sample τ) : Vec τ :=
  match l.2 with
  | .inl k => localVal M (x l.1) k
  | .inr k => jointVal (x l.1) (x (!l.1)) k

theorem value_sub (M : Machine Q A) (l : Label Q A) (x y : Sample τ) :
    value M l (x-y) = value M l x - value M l y := by
  obtain ⟨z,k|k⟩ := l
  · change localVal M (x z - y z) k = localVal M (x z) k - localVal M (y z) k
    cases k with
    | w r c => cases h : M.action r <;> simp [localVal, h, sub_sub_sub_comm]
    | p r c i => cases h : M.action r <;> simp [localVal, h, sub_sub_sub_comm]
    | _ => simp [localVal]
  · change jointVal (x z - y z) (x (!z) - y (!z)) k =
      jointVal (x z) (x (!z)) k - jointVal (y z) (y (!z)) k
    cases k <;> simp [jointVal, sub_sub_sub_comm]


@[simp] theorem get_smul (c : K) (x : Vec τ) (p : Path) (s : Slot) :
    get (c • x) p s = c • get x p s := by
  unfold get
  split <;> simp

@[simp] theorem hide_smul (c : K) (P : Path → Slot → Prop) (x : Vec τ) :
    hide P (c • x) = c • hide P x := by
  apply vec_ext
  intro p s h
  by_cases e : P p s <;> simp [e]

@[simp] theorem D_smul (c : K) (i : Bool) (x : Vec τ) :
    D i (c • x) = c • D i x := by
  apply vec_ext
  intro p s h
  cases s <;> simp [h]

@[simp] theorem T_smul (c : K) (x : Pair τ) : T (c • x) = c • T x := by
  apply vec_ext
  intro p s h
  cases p <;> cases s <;> simp

@[simp] theorem F_smul (c : K) (r : Guard Q A) (a : Act Q A) (i : Bool) (x : Pair τ) :
    F r a i (c • x) = c • F r a i x := by
  apply vec_ext
  intro p s h
  cases p with
  | nil => simp [F]
  | cons j p =>
    cases s with
    | root => simp [F,h]
    | tail i d => cases d <;> simp [F,h] at *

@[simp] theorem donors_smul (k : K) (c : Col) (u : Layer τ) :
    donors c (k • u) = k • donors c u := by
  funext j; cases j <;> rfl

theorem value_smul (M : Machine Q A) (l : Label Q A) (k : K) (x : Sample τ) :
    value M l (k • x) = k • value M l x := by
  obtain ⟨z,i|i⟩ := l
  · change localVal M (k • x z) i = k • localVal M (x z) i
    cases i with
    | w r c => cases h : M.action r <;> simp [localVal,h,smul_sub]
    | p r c i => cases h : M.action r <;> simp [localVal,h,smul_sub]
    | _ => simp [localVal]
  · change jointVal (k • x z) (k • x (!z)) i = k • jointVal (x z) (x (!z)) i
    cases i <;> simp [jointVal,smul_sub]

def linear (M : Machine Q A) (l : Label Q A) : Sample τ →ₗ[K] Vec τ where
  toFun := value M l
  map_add' := (AddMonoidHom.ofMapSub (value (τ:=τ) M l) (value_sub M l)).map_add
  map_smul' := value_smul M l

def model (τ : Tape K Q A) (M : Machine Q A) : Template Q A (Row K (Sample τ)) :=
  fun l => (LinearMap.ker (linear (τ:=τ) M l)).dualAnnihilator

abbrev U (τ : Tape K Q A) (M : Machine Q A) (z : Bool) := site (model τ M) z
abbrev E (τ : Tape K Q A) (M : Machine Q A) (z : Bool) := edge (model τ M) z


theorem rel_model (M : Machine Q A) (l : Label Q A) (x y : Sample τ) :
    rel (model τ M l) x y ↔ value M l x = value M l y := by
  rw [rel, model, Subspace.dualAnnihilator_dualCoannihilator_eq,LinearMap.mem_ker,
    map_sub,sub_eq_zero]
  rfl
variable {M : Machine Q A} {x y : Sample τ} {z : Bool} {c : Col}

@[simp] theorem rel_frame :
    rel (U τ M z (.frame c)) x y ↔ x z c = y z c := rel_model M _ _ _

theorem rel_local {k : SiteKey Q A} :
    rel (U τ M z k) x y ↔ localVal M (x z) k = localVal M (y z) k := rel_model M _ _ _

theorem rel_joint {k : EdgeKey Q A} :
    rel (E τ M z k) x y ↔ jointVal (x z) (x (!z)) k = jointVal (y z) (y (!z)) k :=
  rel_model M (z,.inr k) x y

@[simp] theorem rel_state {q : Q} :
    rel (U τ M z (.state c q)) x y ↔ Supports (State τ q) (x z c-y z c) :=
  (rel_model M _ _ _).trans (hide_eq_iff _ _ _)

@[simp] theorem rel_digit {i : Bool} {b : Option A} :
    rel (U τ M z (.digit c i b)) x y ↔ Supports (Digit τ i b) (x z c-y z c) :=
  (rel_model M _ _ _).trans (hide_eq_iff _ _ _)

@[simp] theorem rel_aux {i : Bool} :
    rel (U τ M z (.aux c i)) x y ↔ Supports (Tail i) (x z c-y z c) :=
  (rel_model M _ _ _).trans (hide_eq_iff _ _ _)

@[simp] theorem rel_frames :
    rel (frames (U τ M z)) x y ↔ x z = y z := by
  simp only [frames, rel_sup, rel_frame]
  exact ⟨fun ⟨⟨h0,h1⟩,h2⟩ => by funext k; fin_cases k <;> assumption,
    fun h => by simp [h]⟩

@[simp] theorem rel_src :
    rel (src (U τ M z) c) x y ↔ donors c (x z) = donors c (y z) := by
  simp only [src, pairAt, rel_sup, rel_frame]
  exact ⟨fun h => by funext j; cases j; exact h.1; exact h.2,
    fun h => ⟨congrFun h false, congrFun h true⟩⟩

theorem packet_eq [Fintype Q] [Fintype A] :
    packet (U τ M z) = frames (U τ M z) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    apply le_def.mpr
    intro x y h
    rw [rel_frames] at h
    exact rel_local.mpr (by rw [h])
  · unfold frames
    apply sup_le
    · apply sup_le <;> exact Finset.le_sup (f := U τ M z) (Finset.mem_univ _)
    · exact Finset.le_sup (f := U τ M z) (Finset.mem_univ _)

variable {r : Guard Q A} {a : Act Q A} {i : Bool}

theorem test_ok (h : rel (test (U τ M z) r c) x y) :
    Supports (Enabled τ r.1 r.2) (x z c-y z c) := by
  simp only [test, rel_sup, rel_state, rel_digit] at h
  exact guard_of h.1.1 (fun j => by cases j; exact h.1.2; exact h.2)

theorem guard_ok (h : rel (guardPair (U τ M z) r c) x y) :
    ∀ j, Supports (Enabled τ r.1 r.2) ((donors c (x z) - donors c (y z)) j) := by
  rw [guardPair, pairAt, rel_sup] at h
  intro j
  cases j
  · exact test_ok h.1
  · exact test_ok h.2

theorem L_ok (h : rel (pairL (U τ M z) c i) x y) :
    ∀ j, Supports (Tail i) ((donors c (x z) - donors c (y z)) j) := by
  rw [pairL, pairAt, rel_sup] at h
  intro j
  cases j
  · exact rel_aux.mp h.1
  · exact rel_aux.mp h.2

theorem R_ok {b : Option A} (h : rel (pairR (U τ M z) c i b) x y) :
    ∀ j, Supports (Digit τ i b) ((donors c (x z) - donors c (y z)) j) := by
  rw [pairR, pairAt, rel_sup] at h
  intro j
  cases j
  · exact rel_digit.mp h.1
  · exact rel_digit.mp h.2

private theorem sub_eq_sub_comm {G : Type} [AddCommGroup G] {x y z t : G} :
    x-y = z-t ↔ x-z = y-t := by
  rw [← sub_eq_zero, sub_sub_sub_comm, sub_eq_zero]

theorem rel_d :
    rel (E τ M z (.d c i)) x y ↔ x (!z) c - y (!z) c = D i (x z c - y z c) := by
  rw [rel_joint, jointVal, jointVal, D_sub, sub_eq_sub_comm]

theorem D_ok (h : rel (pairD (E τ M z) c i) x y) :
    donors c (x (!z)) - donors c (y (!z)) = ds i (donors c (x z) - donors c (y z)) := by
  rw [pairD, pairAt, rel_sup] at h
  funext j
  cases j
  · exact rel_d.mp h.1
  · exact rel_d.mp h.2

theorem rel_t :
    rel (E τ M z (.t r c)) x y ↔ x (!z) c - y (!z) c = T (donors c (x z) - donors c (y z)) := by
  rw [rel_joint, jointVal, jointVal, T_sub, sub_eq_sub_comm]

theorem rel_w (ha : M.action r = some a) :
    rel (U τ M z (.w r c)) x y ↔ x z c - y z c = D (!a.s) (T (donors c (x z) - donors c (y z))) := by
  rw [rel_local, localVal, localVal, ha, T_sub, D_sub]
  exact sub_eq_sub_comm

theorem rel_p (ha : M.action r = some a) :
    rel (U τ M z (.p r c i)) x y ↔ x z c - y z c = F r a i (donors c (x z) - donors c (y z)) := by
  rw [rel_local, localVal, localVal, ha, F_sub]
  exact sub_eq_sub_comm

end Amplify.Rank.Tree

