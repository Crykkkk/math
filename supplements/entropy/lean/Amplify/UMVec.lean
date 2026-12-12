import Amplify.UData
import Amplify.UMBridge

/-! Each frame has one coordinate per root plus its positive stack depths. Top digits share the root coordinate. -/
noncomputable section
namespace Amplify.U.Routes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]

variable (R : Routes τ)

def valid (v : R.V) : Slot → Prop
  | .root => True
  | .tail i d => d < ((R.loc v).stack i).length

def coords : Finset (R.V × Slot) :=
  univ.biUnion fun v => insert (v, .root) (univ.biUnion fun i : Bool =>
    (range ((R.loc v).stack i).length).image fun d => (v,.tail i d))

@[simp] theorem mem_coords (v : R.V) (s : Slot) :
    (v,s) ∈ R.coords ↔ R.valid v s := by
  cases s with
  | root => simp [coords,valid]
  | tail i d => cases i <;> simp [coords,valid]

abbrev Index := ↥R.coords
abbrev Vec (K : Type) := R.Index → K
abbrev Layer (K : Type) := Column → R.Vec K
abbrev Space (K : Type) := Bool → R.Layer K
abbrev Sources (K : Type) (r : I) := Fin (τ.rule r).k → R.Vec K
abbrev Active (r : I) := {p : Fin (τ.rule r).k × R.V // (τ.rule r).meets p.1 (R.loc p.2)}

def extend (f : R.V → Slot → K) : R.Vec K := fun k => f k.val.1 k.val.2

def hidden (P : R.V → Slot → Prop) : Set R.Index := fun k => P k.val.1 k.val.2

def get (x : R.Vec K) (v : R.V) (s : Slot) : K :=
  if h : (v,s) ∈ R.coords then x ⟨(v,s),h⟩ else 0

def Supported (P : R.V → Slot → Prop) (x : R.Vec K) :=
  ∀ k, k ∉ R.hidden P → x k = 0

def state (q : Q) (v : R.V) (s : Slot) := s = .root ∧ (R.loc v).q = q
def digit (i : Bool) (b : Option A) (v : R.V) : Slot → Prop
  | .root => ((R.loc v).stack i).head? = b
  | .tail j d => j = i ∧ ((R.loc v).stack i)[d+1]? = b
def side (i : Bool) (_ : R.V) : Slot → Prop
  | .root => False
  | .tail j _ => j = i
def active (r : I) (u : Fin (τ.rule r).k) (v : R.V) (s : Slot) :=
  s = .root ∧ (τ.rule r).meets u (R.loc v)

variable {R}
@[simp] theorem get_sub (x y : R.Vec K) (v : R.V) (s : Slot) :
    R.get (x-y) v s = R.get x v s - R.get y v s := by
  unfold get
  split <;> simp

@[simp] theorem get_smul (k : K) (x : R.Vec K) (v : R.V) (s : Slot) :
    R.get (k • x) v s = k • R.get x v s := by
  unfold get
  split <;> simp

@[simp] theorem get_zero (v : R.V) (s : Slot) : R.get (0 : R.Vec K) v s = 0 := by simp [get]

@[simp] theorem get_extend (f : R.V → Slot → K) (v : R.V) (s : Slot) :
    R.get (R.extend f) v s = if R.valid v s then f v s else 0 := by
  simp [get,extend]

theorem invalid (x : R.Vec K) {v : R.V} {s : Slot} (h : ¬ R.valid v s) :
    R.get x v s = 0 := by simp [get,h]

theorem vec_ext {x y : R.Vec K}
    (he : ∀ v s, R.valid v s → R.get x v s = R.get y v s) : x = y := by
  funext k
  rcases k with ⟨⟨v,s⟩,h⟩
  simpa only [get,dif_pos h] using he v s ((R.mem_coords v s).mp h)

theorem support_iff {P : R.V → Slot → Prop} {x : R.Vec K} :
    R.Supported P x ↔ ∀ v s, ¬ P v s → R.get x v s = 0 := by
  constructor
  · intro h v s hs
    unfold get
    split
    · exact h _ hs
    · rfl
  · rintro he ⟨⟨v,s⟩,hk⟩ h
    simpa only [get,dif_pos hk] using he v s h

theorem outside {P : R.V → Slot → Prop} {x : R.Vec K} (h : R.Supported P x)
    (v : R.V) (s : Slot) (hs : ¬ P v s) : R.get x v s = 0 := (support_iff.mp h) v s hs

theorem side_root {x : R.Vec K} {i : Bool} (h : R.Supported (R.side i) x) (v : R.V) :
    R.get x v .root = 0 := outside h v .root id

theorem active_tail {x : R.Vec K} {r : I} {u : Fin (τ.rule r).k}
    (h : R.Supported (R.active r u) x) (v : R.V) (i : Bool) (d : ℕ) :
    R.get x v (.tail i d) = 0 := outside h v _ (by simp [active])

theorem guard_support {x : R.Vec K} {r : I} {u : Fin (τ.rule r).k}
    (hs : R.Supported (R.state ((τ.rule r).old u)) x)
    (hp : R.Supported (R.digit true ((τ.rule r).top true)) x)
    (hq : (τ.rule r).both = true → R.Supported (R.digit false ((τ.rule r).top false)) x) :
    R.Supported (R.active r u) x := by
  refine support_iff.mpr ?_
  intro v s hn
  by_contra hne
  have hit {P : R.V → Slot → Prop} (h : R.Supported P x) : P v s :=
    by_contra fun h' => hne (outside h v s h')
  obtain ⟨eq,hstate⟩ := hit hs
  subst s
  apply hn
  refine ⟨rfl,hstate,?_⟩
  intro i hi
  cases i
  · exact hit (hq (hi.resolve_right Bool.false_ne_true))
  · exact hit hp

def hide (R : Routes τ) (P : R.V → Slot → Prop) (x : R.Vec K) : R.Vec K :=
  fun k => if k ∈ R.hidden P then 0 else x k

@[simp] theorem hide_sub (P : R.V → Slot → Prop) (x y : R.Vec K) :
    R.hide P (x-y) = R.hide P x - R.hide P y := by
  funext k
  by_cases h : k ∈ R.hidden P <;> simp [hide,h]

@[simp] theorem hide_smul (k : K) (P : R.V → Slot → Prop) (x : R.Vec K) :
    R.hide P (k • x) = k • R.hide P x := by
  funext i
  by_cases h : i ∈ R.hidden P <;> simp [hide,h]

theorem hide_eq_iff (P : R.V → Slot → Prop) (x y : R.Vec K) :
    R.hide P x = R.hide P y ↔ R.Supported P (x-y) := by
  constructor
  · intro h i hi
    exact sub_eq_zero.mpr (by simpa [hide,hi] using congrFun h i)
  · intro h
    funext i
    by_cases hi : i ∈ R.hidden P
    · simp [hide,hi]
    · simpa [hide,hi] using (sub_eq_zero.mp (h i hi) : x i = y i)

end Amplify.U.Routes

