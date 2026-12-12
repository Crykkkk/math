import Amplify.UMPShift

/-! Six frames and the explicit linear readouts over an arbitrary field. -/
noncomputable section
namespace Amplify.U.PartialRoutes
open Classical Finset
open Amplify.Model (Slot atDepth)
variable {Q A I : Type} {τ : Table Q A I} {K : Type} [Field K]
open Amplify.Rank.Tree (rel Row rel_sup)
variable (R : PartialRoutes τ)

def donors (r : I) (c : Column) (x : R.Layer K) : R.Sources K r :=
  fun b => x ((τ.rule r).pat.src c b)

def wVal (r : I) (c : Column) (j : Fin (τ.rule r).l) (x : R.Layer K) : R.Vec K :=
  x ((τ.rule r).pat.dst c j) - R.D (!(τ.rule r).dir) (R.T r j (R.donors r c x))

def pVal (r : I) (c : Column) (j : Fin (τ.rule r).l) (i : Bool) (x : R.Layer K) : R.Vec K :=
  x ((τ.rule r).pat.dst c j) - R.F r j i (R.donors r c x)

def tVal (r : I) (c : Column) (j : Fin (τ.rule r).l) (x y : R.Layer K) : R.Vec K :=
  y ((τ.rule r).pat.dst c j) - R.T r j (R.donors r c x)

def dVal (c : Column) (i : Bool) (x y : R.Layer K) : R.Vec K := y c - R.D i (x c)

def siteVal (x : R.Layer K) : SiteKey τ → R.Vec K
  | .x c => x c
  | .state c q => R.hide (R.state q) (x c)
  | .digit c i b => R.hide (R.digit i b) (x c)
  | .aux c i => R.hide (R.side i) (x c)
  | .w ⟨r,c,j⟩ => R.wVal r c j x
  | .p ⟨r,c,j⟩ i => R.pVal r c j i x
  | .t ⟨r,c,j⟩ => R.tVal r c j x x

def edgeVal (x y : R.Layer K) : EdgeKey τ → R.Vec K
  | .d c i => R.dVal c i x y
  | .t ⟨r,c,j⟩ => if (τ.rule r).moving then R.tVal r c j x y else 0

def value (l : Key τ) (x : R.Space K) : R.Vec K :=
  match l.2 with
  | .inl j => R.siteVal (x l.1) j
  | .inr j => R.edgeVal (x l.1) (x (!l.1)) j

@[simp] theorem donors_sub (r : I) (c : Column) (x y : R.Layer K) :
    R.donors r c (x-y) = R.donors r c x - R.donors r c y := rfl

@[simp] theorem donors_smul (r : I) (c : Column) (k : K) (x : R.Layer K) :
    R.donors r c (k • x) = k • R.donors r c x := rfl

@[simp] theorem donors_zero (r : I) (c : Column) : R.donors r c (0 : R.Layer K) = 0 := rfl

theorem value_sub (l : Key τ) (x y : R.Space K) :
    R.value l (x-y) = R.value l x - R.value l y := by
  obtain ⟨z,u|e⟩ := l
  · change R.siteVal (x z - y z) u = R.siteVal (x z) u - R.siteVal (y z) u
    cases u with
    | w p | p p i | t p =>
      obtain ⟨r,c,j⟩ := p
      simp [siteVal,wVal,pVal,tVal,sub_sub_sub_comm]
    | _ => simp [siteVal]
  · change R.edgeVal (x z - y z) (x (!z) - y (!z)) e =
      R.edgeVal (x z) (x (!z)) e - R.edgeVal (y z) (y (!z)) e
    cases e with
    | d c i => simp [edgeVal,dVal,sub_sub_sub_comm]
    | t p =>
      obtain ⟨r,c,j⟩ := p
      cases h : (τ.rule r).moving <;> simp [edgeVal,tVal,sub_sub_sub_comm,h]

theorem value_smul (l : Key τ) (k : K) (x : R.Space K) :
    R.value l (k • x) = k • R.value l x := by
  obtain ⟨z,u|e⟩ := l
  · change R.siteVal (k • x z) u = k • R.siteVal (x z) u
    cases u with
    | w p | p p i | t p =>
      obtain ⟨r,c,j⟩ := p
      simp [siteVal,wVal,pVal,tVal,smul_sub]
    | _ => simp [siteVal]
  · change R.edgeVal (k • x z) (k • x (!z)) e = k • R.edgeVal (x z) (x (!z)) e
    cases e with
    | d c i => simp [edgeVal,dVal,smul_sub]
    | t p =>
      obtain ⟨r,c,j⟩ := p
      cases h : (τ.rule r).moving <;> simp [edgeVal,tVal,smul_sub,h]

def linear (K : Type) [Field K] (l : Key τ) : R.Space K →ₗ[K] R.Vec K where
  toFun := R.value l
  map_add' := (AddMonoidHom.ofMapSub (R.value l) (R.value_sub l)).map_add
  map_smul' := R.value_smul l

def values (K : Type) [Field K] : Values τ (Row K (R.Space K)) :=
  fun l => (LinearMap.ker (R.linear K l)).dualAnnihilator

abbrev U (K : Type) [Field K] (z : Bool) := site (R.values K) z
abbrev E (K : Type) [Field K] (z : Bool) := edge (R.values K) z

theorem rel_model (l : Key τ) (x y : R.Space K) :
    rel (R.values K l) x y ↔ R.value l x = R.value l y := by
  rw [rel, values, Subspace.dualAnnihilator_dualCoannihilator_eq,LinearMap.mem_ker, map_sub,sub_eq_zero]
  rfl

variable {R : PartialRoutes τ} {r : I} {j : Fin (τ.rule r).l} {c : Column} {z i : Bool}
    {x y : R.Space K}

theorem rel_all {B W : Type} [Fintype B] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : B → Row K W} {x y : W} :
    rel (univ.sup f) x y ↔ ∀ b, rel (f b) x y := by
  have aux (s : Finset B) : rel (s.sup f) x y ↔ ∀ b ∈ s, rel (f b) x y := by
    induction s using Finset.induction_on with
    | empty => simp [rel]
    | insert b s hb ih => rw [sup_insert,rel_sup,ih]; simp
  simpa using aux univ

theorem rel_site {u : SiteKey τ} : rel (R.U K z u) x y ↔ R.siteVal (x z) u = R.siteVal (y z) u :=
  R.rel_model (z,.inl u) x y

theorem rel_edge {e : EdgeKey τ} : rel (R.E K z e) x y ↔
    R.edgeVal (x z) (x (!z)) e = R.edgeVal (y z) (y (!z)) e :=
  R.rel_model (z,.inr e) x y

@[simp] theorem rel_x : rel (R.U K z (.x c)) x y ↔ x z c = y z c := rel_site

@[simp] theorem rel_state {q : Q} :
    rel (R.U K z (.state c q)) x y ↔ R.Supported (R.state q) ((x-y) z c) :=
  rel_site.trans (hide_eq_iff _ _ _)

@[simp] theorem rel_digit {b : Option A} :
    rel (R.U K z (.digit c i b)) x y ↔ R.Supported (R.digit i b) ((x-y) z c) :=
  rel_site.trans (hide_eq_iff _ _ _)

@[simp] theorem rel_aux :
    rel (R.U K z (.aux c i)) x y ↔ R.Supported (R.side i) ((x-y) z c) :=
  rel_site.trans (hide_eq_iff _ _ _)

end Amplify.U.PartialRoutes

