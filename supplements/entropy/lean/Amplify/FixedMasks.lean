import Amplify.FixedRect
import Amplify.ModelLaw
import Amplify.CQUniform

/-! Joint privacy and decoding. The site index can consist of one site,
or the central pair. A single map uses all k source columns and all l
destination slots together. No component is assumed injective. -/
noncomputable section
namespace Amplify.Fixed.Rect
open Classical Obs
variable {k l : ℕ} {S V : Type} [AddCommGroup V]
    (p : Pattern k l) (c : Column)

abbrev Sample (S V : Type) := S → Column → V

def columns (x : Sample S V) {n : ℕ} (a : Fin n → Column) : S → Fin n → V :=
  fun s i => x s (a i)

def readCols {n : ℕ} (a : Fin n → Column) :
    Sample S V →+ (S → Fin n → V) where
  toFun x := columns x a
  map_zero' := rfl
  map_add' _ _ := rfl

def mask (T : (S → Fin k → V) →+ (S → Fin l → V)) :
    Sample S V →+ (S → Fin l → V) :=
  readCols (p.dst c) - T.comp (readCols (p.src c))

theorem fill (y : S → Fin l → V) :
    ∃ x : Sample S V, readCols (p.src c) x = 0 ∧ readCols (p.dst c) x = y := by
  let x : Sample S V := fun s b =>
    if h : ∃ j, p.dst c j = b then y s h.choose else 0
  refine ⟨x,?_,?_⟩
  · funext s i
    have h : ¬ ∃ j, p.dst c j = p.src c i := fun ⟨j,e⟩ => p.separate c i j e.symm
    exact dif_neg h
  · funext s j
    have h : ∃ t, p.dst c t = p.dst c j := ⟨j,rfl⟩
    change x s (p.dst c j) = _
    rw [show x s (p.dst c j) = y s h.choose from dif_pos h,
      p.dst_inj c h.choose_spec]

theorem stable_map {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (g : X →+ Y) :
    Model.Stable (read g) := by
  intro x y d
  simp only [rel_read,map_add,add_left_inj]

variable [Fintype V] [Fintype S]

theorem joint_privacy (T : (S → Fin k → V) →+ (S → Fin l → V)) :
    mi (Law.uniform (Sample S V)).H (read (mask p c T)) (read (readCols (p.src c))) = 0 := by
  apply Model.zero_mi (stable_map _) (stable_map _)
  intro y
  obtain ⟨d,src,dst⟩ := fill p c (mask p c T y)
  refine ⟨d,?_,?_⟩
  · rw [rel_read]
    change readCols (p.dst c) d - T (readCols (p.src c) d) = _
    rw [src,map_zero,sub_zero,dst]
  · rw [rel_read,src,map_zero]

/-- The decoding term charges one joint conditional entropy, even for
read-back where an individual slot loses fifteen of sixteen inputs. -/
theorem joint_decode {G : Type} (guard : (S → Fin k → V) → G)
    (T : (S → Fin k → V) →+ (S → Fin l → V))
    (inj : ∀ x y, guard x = guard y → T x = T y → x = y) :
    condH (Law.uniform (Sample S V)).H (read (readCols (p.src c)))
      (read (guard ∘ readCols (p.src c)) ⊔ read (mask p c T) ⊔
        read (readCols (p.dst c))) = 0 := by
  apply condH_zero
  apply le_def.mpr
  intro x y h
  simp only [rel_sup,rel_read,Function.comp_apply] at h ⊢
  obtain ⟨⟨g,m⟩,d⟩ := h
  apply inj _ _ g
  change readCols (p.dst c) x - T (readCols (p.src c) x) =
    readCols (p.dst c) y - T (readCols (p.src c) y) at m
  rw [d] at m
  exact sub_right_injective m

end Amplify.Fixed.Rect

namespace Amplify.Fixed
open Classical Obs

variable {I J V : Type} [AddCommGroup V]

/-- Route arbitrary selected coordinates into a disjoint list of output
ports, filling every unused port with zero. -/
def scatter (e : I ↪ J) : (I → V) →+ (J → V) where
  toFun x j := if h : ∃ i, e i = j then x h.choose else 0
  map_zero' := by funext j; split <;> rfl
  map_add' x y := by funext j; simp only [Pi.add_apply]; split <;> simp

theorem scatter_read (e : I ↪ J) (x : I → V) (i : I) : scatter e x (e i) = x i := by
  have h : ∃ t, e t = e i := ⟨i,rfl⟩
  change (if g : ∃ t, e t = e i then x g.choose else 0) = _
  rw [dif_pos h,e.injective h.choose_spec]

theorem scatter_inj (e : I ↪ J) : Function.Injective (scatter (V:=V) e) := by
  intro x y h
  funext i
  rw [← scatter_read e x i, h,scatter_read]

def project (s : Set I) : (I → V) →+ (s → V) where
  toFun x i := x i.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem guard_decode (s : Set I) (e : s ↪ J) (x y : I → V)
    (g : project sᶜ x = project sᶜ y)
    (h : scatter e (project s x) = scatter e (project s y)) : x = y := by
  funext i
  by_cases a : i ∈ s
  · exact congrFun (scatter_inj e h) ⟨i,a⟩
  · exact congrFun g ⟨i,a⟩

end Amplify.Fixed
