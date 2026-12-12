import Amplify.FixImplRoutes

/-! A binary coordinate for each root and for every positive stack depth
through the bottom symbol. Two auxiliary summands of Frame.Family are
visible through all projections and do not affect any hidden dimension. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

variable (R : Routes M a n)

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

abbrev Index := Frame.Family n R.coords
abbrev Vec := R.Index → Fin 2
abbrev Space := Frame.Space R.Index
abbrev Sources (r : Tag M) := Fin r.k → R.Vec
abbrev Active (r : Tag M) := Fin r.k × {v : R.V // (R.loc v).meets a r}

def extend (f : R.V → Slot → Fin 2) : R.Vec
  | .inr (.inr k) => f k.val.1 k.val.2
  | _ => 0

def hidden (P : R.V → Slot → Prop) : Set R.Index
  | .inr (.inr k) => P k.val.1 k.val.2
  | _ => False

def get (x : R.Vec) (v : R.V) (s : Slot) : Fin 2 :=
  if h : (v,s) ∈ R.coords then x (.inr (.inr ⟨(v,s),h⟩)) else 0

def Clean (x : R.Vec) := (∀ i, x (.inl i) = 0) ∧ ∀ i, x (.inr (.inl i)) = 0

def Supported (P : R.V → Slot → Prop) (x : R.Vec) :=
  ∀ k, k ∉ R.hidden P → x k = 0

def state (q : State Q) (v : R.V) (s : Slot) := s = .root ∧ (R.loc v).state = q
def digit (i : Bool) (b : Option A) (v : R.V) : Slot → Prop
  | .root => ((R.loc v).stack i).head? = b
  | .tail j d => j = i ∧ ((R.loc v).stack i)[d+1]? = b
def side (i : Bool) (_ : R.V) : Slot → Prop
  | .root => False
  | .tail j _ => j = i
def active (r : Tag M) (v : R.V) (s : Slot) := s = .root ∧ (R.loc v).meets a r

variable {R}
@[simp] theorem get_sub (x y : R.Vec) (v : R.V) (s : Slot) :
    R.get (x-y) v s = R.get x v s - R.get y v s := by
  unfold get
  split <;> simp

@[simp] theorem get_zero (v : R.V) (s : Slot) : R.get 0 v s = 0 := by simp [get]

@[simp] theorem get_extend (f : R.V → Slot → Fin 2) (v : R.V) (s : Slot) :
    R.get (R.extend f) v s = if R.valid v s then f v s else 0 := by
  simp [get,extend]

theorem invalid (x : R.Vec) {v : R.V} {s : Slot} (h : ¬ R.valid v s) :
    R.get x v s = 0 := by simp [get,h]

theorem clean_extend (f : R.V → Slot → Fin 2) : R.Clean (R.extend f) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem clean_zero : R.Clean 0 := ⟨fun _ => rfl,fun _ => rfl⟩

theorem clean_sub {x y : R.Vec} (hx : R.Clean x) (hy : R.Clean y) : R.Clean (x-y) :=
  ⟨fun i => by simp [hx.1,hy.1],fun i => by simp [hx.2,hy.2]⟩

theorem vec_ext {x y : R.Vec} (hx : R.Clean x) (hy : R.Clean y)
    (he : ∀ v s, R.valid v s → R.get x v s = R.get y v s) : x = y := by
  funext k
  rcases k with i | (i | ⟨⟨v,s⟩,h⟩)
  · rw [hx.1,hy.1]
  · rw [hx.2,hy.2]
  · simpa only [get,dif_pos h] using he v s ((R.mem_coords v s).mp h)

theorem support_iff {P : R.V → Slot → Prop} {x : R.Vec} :
    R.Supported P x ↔ R.Clean x ∧ ∀ v s, ¬ P v s → R.get x v s = 0 := by
  constructor
  · intro h
    refine ⟨⟨fun i => h _ id,fun i => h _ id⟩,?_⟩
    intro v s hs
    unfold get
    split
    · exact h _ hs
    · rfl
  · rintro ⟨hx,he⟩ (i|i|⟨⟨v,s⟩,hk⟩) h
    · exact hx.1 i
    · exact hx.2 i
    · simpa only [get,dif_pos hk] using he v s h

theorem supported_clean {P : R.V → Slot → Prop} {x : R.Vec} (h : R.Supported P x) :
    R.Clean x := (support_iff.mp h).1

theorem outside {P : R.V → Slot → Prop} {x : R.Vec} (h : R.Supported P x)
    (v : R.V) (s : Slot) (hs : ¬ P v s) : R.get x v s = 0 := (support_iff.mp h).2 v s hs

theorem side_root {x : R.Vec} {i : Bool} (h : R.Supported (R.side i) x) (v : R.V) :
    R.get x v .root = 0 := outside h v .root id

theorem active_tail {x : R.Vec} {r : Tag M} (h : R.Supported (R.active r) x)
    (v : R.V) (i : Bool) (d : ℕ) : R.get x v (.tail i d) = 0 :=
  outside h v _ (by simp [active])

theorem guard_support {x : R.Vec} {r : Tag M}
    (hs : R.Supported (R.state r.old) x)
    (hp : R.Supported (R.digit r.dir (r.popTop a)) x)
    (hq : r.both = true → R.Supported (R.digit (!r.dir) r.keepTop) x) :
    R.Supported (R.active r) x := by
  refine support_iff.mpr ⟨supported_clean hs,?_⟩
  intro v s hn
  by_contra hne
  have hit {P : R.V → Slot → Prop} (h : R.Supported P x) : P v s :=
    by_contra fun h' => hne (outside h v s h')
  obtain ⟨eq,hstate⟩ := hit hs
  subst s
  exact hn ⟨rfl,hstate,hit hp,fun b => hit (hq b)⟩

end Amplify.Fixed.Impl.Routes
