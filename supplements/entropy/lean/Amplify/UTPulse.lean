import Amplify.UTBody
import Amplify.UMTag

/-! A mark at index i has a single 1 in binary position i. Its square
has the single 1 in position 2i+1. Detecting a malformed prefix needs
only one or two positions. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Select
variable {J : Type}

abbrev Slots (J : Type) := Option (Option J)
abbrev Tags (J : Type) := List (Select.Letter J)
abbrev Programs (J : Type) := ℕ → List (J → Bool) → Prop

def payload (w : Tags J) : List (J → Bool) := w.map fun b j => b (some (some j))
def lower (x : Slots J → ℝ) (j : J) := x (some (some j))

def attach (i : ℕ) (x : J → ℝ) : Slots J → ℝ
  | none => mark i
  | some none => (mark i:ℝ)^2
  | some (some j) => x j

def put (i : ℕ) (v : List (J → Bool)) : Tags J :=
  v.mapIdx fun n b j => match j with
    | none => decide (n = i)
    | some none => decide (n = 2*i+1)
    | some (some a) => b a

@[simp] theorem payload_length (w : Tags J) : (payload w).length = w.length := by simp [payload]
@[simp] theorem put_length (i : ℕ) (v : List (J → Bool)) : (put i v).length = v.length := by
  simp [put]
@[simp] theorem payload_put (i : ℕ) (v : List (J → Bool)) : payload (put i v) = v := by
  apply List.ext_getElem (by simp)
  intro n h k
  funext j
  simp [payload,put]

theorem payload_corner (w : Tags J) (j : J) :
    corner (payload w) j = corner w (some (some j)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change corner ((fun a => b (some (some a))) :: payload w) j = _
    rw [corner_cons,corner_cons,ih]

theorem payload_cube {w : Tags J} {x : Slots J → ℝ} (h : x ∈ cube w) :
    lower x ∈ cube (payload w) := by
  intro j
  rw [payload_length,payload_corner]
  exact h _

def hit (w : Tags J) (j : Slots J) (n : ℕ) : Prop := (w.map (fun b => b j))[n]? = some true
def Pulse (w : Tags J) (j : Slots J) (i : ℕ) : Prop :=
  ∀ n (h : n < w.length), w[n] j = true ↔ n = i

def wrong (w : Tags J) (i q : ℕ) : Prop :=
  (hit w none i ∧ hit w none q ∧ i ≠ q) ∨
  (hit w none i ∧ 2*i+1 < w.length ∧ ¬hit w (some none) (2*i+1)) ∨
  (hit w (some none) q ∧ (q ≠ 2*(q/2)+1 ∨ ¬hit w none (q/2)))

def exclude (E : Programs J) (w : Tags J) : Prop :=
  (∃ i q, wrong w i q) ∨
  ∃ i u t, hit w none i ∧ payload w = u ++ t ∧ E i u

variable {w v : Tags J} {i q : ℕ} {j : Slots J} {E : Programs J}

theorem hit_at (h : q < w.length) : hit w j q ↔ w[q] j = true := by
  unfold hit
  rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_map,Option.some.injEq]

theorem hit_lt (h : hit w j q) : q < w.length := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp h
  simpa using l

theorem Pulse.hit_iff (p : Pulse w j i) : hit w j q ↔ q = i ∧ q < w.length := by
  constructor
  · intro h
    exact ⟨(p _ (hit_lt h)).mp ((hit_at (hit_lt h)).mp h),hit_lt h⟩
  · rintro ⟨e,l⟩
    exact (hit_at l).mpr ((p _ l).mpr e)

theorem Pulse.prefix (p : Pulse w j i) (e : v <+: w) : Pulse v j i := by
  intro n hn
  rw [e.getElem hn]
  exact p _ _

theorem pulses (i : ℕ) (v : List (J → Bool)) :
    Pulse (put i v) none i ∧ Pulse (put i v) (some none) (2*i+1) := by
  constructor <;> intro n l <;> simp [put]

theorem not_exclude (a : Pulse w none i) (b : Pulse w (some none) (2*i+1))
    (g : Good (E i) (payload w)) : ¬exclude E w := by
  rintro (⟨p,q,e⟩|⟨p,u,t,h,hp,bad⟩)
  · simp only [wrong,a.hit_iff,b.hit_iff] at e
    omega
  · obtain ⟨rfl,_⟩ := a.hit_iff.mp h
    exact g u ⟨t,hp.symm⟩ bad

theorem put_good {u : List (J → Bool)} (g : Good (E i) u) : Good (exclude E) (put i u) := by
  intro w e
  obtain ⟨a,b⟩ := pulses i u
  apply not_exclude (a.prefix e) (b.prefix e)
  have h : payload w <+: payload (put i u) := e.map _
  exact g.prefix (by rwa [payload_put] at h)

theorem parse (h : ¬exclude E w) :
    ∃ i, Pulse w none i ∧ Pulse w (some none) (2*i+1) ∧
      (i < w.length → Good (E i) (payload w)) := by
  have nw (i q) : ¬ wrong w i q := fun e => h (.inl ⟨i,q,e⟩)
  have second (q) (e : hit w (some none) q) :
      q = 2*(q/2)+1 ∧ hit w none (q/2) := by
    have no : ¬(q ≠ 2*(q/2)+1 ∨ ¬hit w none (q/2)) :=
      fun bad => nw 0 q (.inr (.inr ⟨e,bad⟩))
    simpa only [not_or,not_not] using no
  by_cases has : ∃ i, hit w none i
  · obtain ⟨i,hi⟩ := has
    have uniq (q) (e : hit w none q) : q = i :=
      by_contra fun ne => nw q i (.inl ⟨e,hi,ne⟩)
    refine ⟨i,?_,?_,?_⟩
    · intro q l
      rw [← hit_at l]
      exact ⟨uniq q,fun eq => eq.symm ▸ hi⟩
    · intro q l
      rw [← hit_at l]
      constructor
      · intro e
        obtain ⟨eq,f⟩ := second q e
        have := uniq _ f
        omega
      · rintro rfl
        exact by_contra fun bad => nw i 0 (.inr (.inl ⟨hi,l,bad⟩))
    · rintro _ u ⟨t,e⟩ bad
      exact h (.inr ⟨i,u,t,hi,e.symm,bad⟩)
  · refine ⟨w.length,?_,?_,by simp⟩
    · intro q l
      rw [← hit_at l]
      exact iff_of_false (fun e => has ⟨q,e⟩) (by omega)
    · intro q l
      rw [← hit_at l]
      exact iff_of_false (fun e => has ⟨_,(second q e).2⟩) (by omega)

end Amplify.U.Stream
