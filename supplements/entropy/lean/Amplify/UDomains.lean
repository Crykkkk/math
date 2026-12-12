import Amplify.UTClosed

/-! Source cones. Profiles include one identically zero coordinate, for
the empty subset. Entropy uses natural logarithms throughout. -/
noncomputable section
namespace Amplify.U
open Classical
set_option synthInstance.maxSize 2048

def entropyRaw (K : Type) : Set (Profile K) :=
  {h | ∃ (X : Type) (_ : Fintype X) (μ : Law X) (v : K → Obs X), h = profile μ.H v}

def rankRaw (K k : Type) [Field k] : Set (Profile K) :=
  {h | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (v : K → Submodule k V), h = profile Rank.H v}

def binaryRaw (K : Type) : Set (Profile K) :=
  {h | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (_ : AddCommGroup X) (_ : Module (ZMod 2) X) (_ : AddCommGroup Y) (_ : Module (ZMod 2) Y)
    (v : K → X →ₗ[ZMod 2] Y), h = profile (Law.uniform X).H (fun i => Obs.read (v i))}

theorem binary_entropy {K : Type} : binaryRaw K ⊆ entropyRaw K := by
  rintro h ⟨X,Y,fx,fy,ax,mx,ay,my,v,rfl⟩
  exact ⟨X,fx,Law.uniform X,fun i => Obs.read (v i),rfl⟩

section
variable {E : Type} [Zero E] [Add E] [SMul ℝ E] [TopologicalSpace E]
def closedCone (S : Set E) := closure {g | Hull S g}

variable {S : Set E} {x y : E}
theorem closedCone.basic (hx : x ∈ S) : x ∈ closedCone S :=
  subset_closure (show Hull S x from .basic hx)

theorem closedCone.zero (S : Set E) : 0 ∈ closedCone S :=
  subset_closure (show Hull S 0 from .zero)

theorem closedCone.add [ContinuousAdd E] (hx : x ∈ closedCone S) (hy : y ∈ closedCone S) :
    x+y ∈ closedCone S := by
  refine closure_minimal (s:={g | Hull S g}) (t:={g | g + y ∈ closedCone S}) ?_
    (isClosed_closure.preimage (continuous_id.add continuous_const)) hx
  intro a ha
  refine closure_minimal (s:={g | Hull S g}) (t:={g | a + g ∈ closedCone S}) ?_
    (isClosed_closure.preimage (continuous_const.add continuous_id)) hy
  exact fun b hb => subset_closure (show Hull S (a+b) from .add ha hb)

theorem closedCone.scale [ContinuousConstSMul ℝ E] {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ closedCone S) : c • x ∈ closedCone S := by
  refine closure_minimal (s:={g | Hull S g}) (t:={g | c • g ∈ closedCone S}) ?_
    (isClosed_closure.preimage (continuous_const_smul c)) hx
  exact fun a ha => subset_closure (show Hull S (c • a) from .scale c hc ha)
end

def entropyCone (K : Type) := closedCone (entropyRaw K)
def rankCone (K k : Type) [Field k] := closedCone (rankRaw K k)

def admissible (K : Type) : Set (Profile K) :=
  {h | h ∈ entropyCone K ∨ ∃ (k : Type) (_ : Field k), h ∈ rankCone K k}

variable {Q A I : Type} {T : Table Q A I}
theorem Routes.mem_binary (R : Routes T) :
    profile (Law.uniform R.Binary).H R.binary ∈ binaryRaw (Key T) := by
  refine ⟨R.Binary,R.Vec (ZMod 2),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,R.linear (ZMod 2),?_⟩
  exact congrArg (profile (Law.uniform R.Binary).H) (funext R.binary_linear)

theorem Routes.mem_rank (R : Routes T) (k : Type) [Field k] :
    profile Rank.H (R.values k) ∈ rankRaw (Key T) k :=
  ⟨Module.Dual k (R.Space k),inferInstance,inferInstance,inferInstance,_,rfl⟩

variable [Fintype Q] [Fintype A] [Fintype I]
theorem sound_of_admissible {h : Profile (Key T)} (m : h ∈ admissible (Key T)) : Sound T h := by
  rcases m with h | ⟨k,f,h⟩
  · apply Sound.closed_hull (S:=entropyRaw (Key T)) _ h
    rintro _ ⟨X,_,μ,v,rfl⟩
    exact entropy_sound μ v
  · apply Sound.closed_hull (S:=rankRaw (Key T) k) _ h
    rintro _ ⟨V,_,_,_,v,rfl⟩
    exact rank_sound v

end Amplify.U
