import Amplify.GraphRigid
import Amplify.GraphHolder

/-! Exact erasure of all seven colors. Arbitrary hosts yield a sum over
frame maps. Encoded hosts give the exact colored count with a common
positive factor, provided the patterns use the same set of colors. -/
noncomputable section
namespace Amplify.Graph.Anchor
open Classical
variable {X Y Z : Type}

abbrev Maps (A : Simple X) (H : Simple Z) :=
  {f : X → Z // ∀ x y, A.E x y → H.E (f x) (f y)}

abbrev Listed (g : Raw X) (H : Simple Z) (L : Tag → Z → Prop) :=
  {f : X → Z // (∀ x, L (g.col x) (f x)) ∧ ∀ x y, g.E x y → H.E (f x) (f y)}

abbrev Typed (g : Raw X) (d : Raw Y) :=
  Listed g d.toSimple (fun t y => t = d.col y)

def hom (A : Simple X) (H : Simple Z) :=
  Nat.card (Maps A H)

def listed [Fintype X] [Fintype Z] (g : Raw X) (H : Simple Z) (L : Tag → Z → Prop) :=
  Fintype.card (Listed g H L)

def typed [Fintype X] [Fintype Y] (g : Raw X) (d : Raw Y) :=
  Fintype.card (Typed g d)

variable (g : Raw X) (H : Simple Z)

def rawPart (a : Maps g.graph H) : Frames H :=
  ⟨(fun i => a.val (.inl i), fun t k => a.val (.inr (.inl (t,k)))),
    fun _ _ h => a.property _ _ h,fun _ _ _ h => a.property _ _ h,
    fun _ _ _ h => a.property _ _ ⟨rfl,h⟩⟩

def splitMap (a : Maps g.graph H) :
    Σ f : Frames H, Listed g H f.allow :=
  ⟨rawPart g H a,fun x => a.val (.inr (.inr x)),
    fun _ => ⟨fun _ h => a.property _ _ h,a.property _ _ ⟨rfl,rfl⟩⟩,
    fun _ _ h => a.property _ _ h⟩

def joinMap (r : Σ f : Frames H, Listed g H f.allow) : Maps g.graph H := by
  obtain ⟨f,b⟩ := r
  let a : V X → Z := Sum.elim f.p (Sum.elim (fun q => f.j q.1 q.2) b.val)
  refine ⟨a,?_⟩
  rintro (i|⟨t,k⟩|x) (j|⟨u,l⟩|y) h
  · exact f.pp h
  · exact f.pj l h
  · exact (b.property.1 y).1 i h
  · exact H.sym (f.pj k h)
  · change t = u ∧ cyc k l at h
    obtain ⟨rfl,e⟩ := h
    exact f.jj _ e
  · change t = g.col y ∧ k = 0 at h
    obtain ⟨rfl,rfl⟩ := h
    exact (b.property.1 y).2
  · exact H.sym ((b.property.1 x).1 j h)
  · change u = g.col x ∧ l = 0 at h
    obtain ⟨rfl,rfl⟩ := h
    exact H.sym (b.property.1 x).2
  · exact b.property.2 x y h

def splitEquiv : Maps g.graph H ≃ Σ f : Frames H, Listed g H f.allow where
  toFun := splitMap g H
  invFun := joinMap g H
  left_inv a := by
    apply Subtype.ext
    funext x
    rcases x with i|⟨t,k⟩|x <;> rfl
  right_inv := by
    rintro ⟨⟨⟨p,j⟩,h⟩,⟨a,e⟩⟩
    rfl

theorem split_count [Fintype X] [Fintype Z] :
    hom g.graph H = ∑ f : Frames H, listed g H f.allow :=
  by
    rw [hom,Nat.card_congr (splitEquiv g H),
      Nat.card_eq_fintype_card,Fintype.card_sigma]
    rfl

def Uses (u : Tag → Prop) := ∀ t, u t ↔ ∃ x, g.col x = t
def Live := ∀ x, ∃ y, g.E x y

variable (d : Raw Y) (f : Frames d.graph) (u : Tag → Prop)
def GoodRoot := ∀ t, u t → f.j t 0 = Sum.inr (Sum.inl (t,0))

def multiplier [Fintype Y] :=
  ∑ f : Frames d.graph, if GoodRoot d f u then 1 else 0

theorem multiplier_pos [Fintype Y] : 0 < multiplier d u := by
  have h : GoodRoot d (Frames.standard d) u := fun _ _ => rfl
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨Frames.standard d,Finset.mem_univ _,by rw [if_pos h]; exact Nat.zero_lt_one⟩

theorem ordinary (live : Live g) (a : Listed g d.graph f.allow) (x : X) :
    ∃ y : Y, a.val x = Sum.inr (Sum.inr y) ∧ g.col x = d.col y := by
  obtain ⟨z,hz⟩ := live x
  obtain ⟨w,hw,hc⟩ := f.allowed_out (a.property.1 x)
  obtain ⟨v,hv,hb⟩ := f.allowed_out (a.property.1 z)
  have e := a.property.2 _ _ hz
  rw [hw,hv] at e
  have ne := g.cross hz
  rw [hc,hb] at ne
  cases w with
  | inr y => exact ⟨y,hw,hc⟩
  | inl q =>
    cases v with
    | inl p => exact (ne e.1).elim
    | inr y => exact (ne e.1).elim

theorem needs_root (live : Live g) (use : Uses g u) (a : Listed g d.graph f.allow) :
    GoodRoot d f u := by
  intro t ht
  obtain ⟨x,rfl⟩ := (use _).mp ht
  obtain ⟨y,hy,hc⟩ := ordinary g d f live a x
  obtain ⟨w,hw,hb⟩ := f.root (g.col x)
  have e := (a.property.1 x).2
  rw [hw,hy] at e
  rw [hw]
  cases w with
  | inl q =>
    have hz : q.2 = 0 := e.2
    change g.col x = q.1 at hb
    rw [hb,← hz]
  | inr z =>
    exact (d.cross e (hb.symm.trans hc)).elim

def liftTyped (use : Uses g u) (good : GoodRoot d f u) (a : Typed g d) :
    Listed g d.graph f.allow := by
  refine ⟨fun x => .inr (.inr (a.val x)),?_,fun _ _ e => a.property.2 _ _ e⟩
  intro x
  refine ⟨?_,?_⟩
  · intro i hi
    rw [f.fixed]
    rw [a.property.1 x] at hi
    exact hi
  · rw [good _ ((use _).mpr ⟨x,rfl⟩)]
    exact ⟨a.property.1 x,rfl⟩

theorem lift_bij (live : Live g) (use : Uses g u) (good : GoodRoot d f u) :
    Function.Bijective (liftTyped g d f u use good) := by
  constructor
  · intro a b h
    apply Subtype.ext
    funext x
    exact Sum.inr.inj (Sum.inr.inj (congrArg (fun r => r.val x) h))
  · intro a
    choose y hy hc using ordinary g d f live a
    have he (x z : X) (hz : g.E x z) : d.E (y x) (y z) := by
      have e := a.property.2 x z hz
      rw [hy,hy] at e
      exact e
    exact ⟨⟨y,hc,he⟩,Subtype.ext (funext fun x => (hy x).symm)⟩

theorem encoded_count [Fintype X] [Fintype Y] (live : Live g) (use : Uses g u) :
    hom g.graph d.graph = multiplier d u * typed g d := by
  rw [split_count,multiplier,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  split
  next good =>
    rw [one_mul]
    exact (Fintype.card_congr (Equiv.ofBijective _ (lift_bij g d f u live use good))).symm
  next bad =>
    rw [zero_mul]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun a => bad (needs_root g d f u live use a)⟩

end Amplify.Graph.Anchor
