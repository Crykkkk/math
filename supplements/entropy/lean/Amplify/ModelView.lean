import Amplify.ModelTransport
import Amplify.Good

/-!
The two-site law. Every observation is a GF(2)-linear map of six independent
frames. Coordinates with inactive guards are still defined on the whole space.
-/
noncomputable section
namespace Amplify.Model
open Classical Obs
variable {Q A : Type} {τ : Tape Q A}
abbrev Layer (τ : Tape Q A) := Col → Vec τ
abbrev Sample (τ : Tape Q A) := Bool → Layer τ

def donors (c : Col) (u : Layer τ) : Pair τ :=
  fun j => if j then u (second c) else u (first c)

@[simp] theorem donors_false (c : Col) (u : Layer τ) :
    donors c u false = u (first c) := rfl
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

def model (τ : Tape Q A) (M : Machine Q A) : Template Q A (Obs (Sample τ)) :=
  fun l => read (value M l)

abbrev U (τ : Tape Q A) (M : Machine Q A) (z : Bool) := site (model τ M) z
abbrev E (τ : Tape Q A) (M : Machine Q A) (z : Bool) := edge (model τ M) z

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

def Stable {Ω : Type} [AddCommGroup Ω] (a : Obs Ω) :=
  ∀ x y d, rel a (x+d) (y+d) ↔ rel a x y

theorem model_stable (M : Machine Q A) (l : Label Q A) : Stable (model τ M l) := by
  intro x y d
  have eq (u v : Sample τ) : rel (model τ M l) u v ↔ value M l (u-v) = 0 := by
    simp [model, value_sub, sub_eq_zero]
  rw [eq, eq, add_sub_add_right_eq_sub]

theorem Stable.sup {Ω : Type} [AddCommGroup Ω] {a b : Obs Ω}
    (ha : Stable a) (hb : Stable b) : Stable (a ⊔ b) := by
  intro x y d
  simp only [rel_sup, ha x y d, hb x y d]

theorem u_stable (M : Machine Q A) (z : Bool) (k : SiteKey Q A) :
    Stable (U τ M z k) := model_stable M (z,.inl k)

theorem e_stable (M : Machine Q A) (z : Bool) (k : EdgeKey Q A) :
    Stable (E τ M z k) := model_stable M (z,.inr k)

theorem src_stable (M : Machine Q A) (z : Bool) (c : Col) :
    Stable (src (U τ M z) c) :=
  (u_stable M z (.frame (first c))).sup (u_stable M z (.frame (second c)))

variable {M : Machine Q A} {x y : Sample τ} {z : Bool} {c : Col}

@[simp] theorem rel_frame :
    rel (U τ M z (.frame c)) x y ↔ x z c = y z c := Iff.rfl

theorem rel_local {k : SiteKey Q A} :
    rel (U τ M z k) x y ↔ localVal M (x z) k = localVal M (y z) k := Iff.rfl

theorem rel_joint {k : EdgeKey Q A} :
    rel (E τ M z k) x y ↔ jointVal (x z) (x (!z)) k = jointVal (y z) (y (!z)) k :=
  Iff.rfl

@[simp] theorem rel_state {q : Q} :
    rel (U τ M z (.state c q)) x y ↔ Supports (State τ q) (x z c-y z c) :=
  hide_eq_iff _ _ _

@[simp] theorem rel_digit {i : Bool} {b : Option A} :
    rel (U τ M z (.digit c i b)) x y ↔ Supports (Digit τ i b) (x z c-y z c) :=
  hide_eq_iff _ _ _

@[simp] theorem rel_aux {i : Bool} :
    rel (U τ M z (.aux c i)) x y ↔ Supports (Tail i) (x z c-y z c) :=
  hide_eq_iff _ _ _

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

end Amplify.Model
