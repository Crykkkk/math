import Amplify.FixedPorts

/-! A side of one assigned basis root. A real depth includes the bottom
at depth length. 'none' stands for the zero vector. The equations below
are the shift relations on basis elements, with truncation at both ends. -/
namespace Amplify.Fixed.Digit
variable {A : Type}

abbrev Coord := Option ℕ
def D (l : List A) : Coord → Coord
  | none => none
  | some d => if d < l.length then some (d+1) else none

def pop : Coord → Coord
  | none | some 0 => none
  | some (d+1) => some d

def push : Coord → Coord
  | none | some 0 => none
  | some (d+1) => some (d+2)

def Has (l : List A) (a : Option A) (x : Coord) :=
  ∀ d, x = some d → d ≤ l.length ∧ l[d]? = a

theorem push_shift (l : List A) (b : A) (d : ℕ) :
    D (b::l) (push (some (d+1))) = push (D l (some (d+1))) := by
  by_cases h : d+1 < l.length <;> simp [push,D,h]
  omega

theorem pop_shift (l : List A) (d : ℕ) :
    D l.tail (pop (some (d+1))) = pop (D l (some (d+1))) := by
  by_cases h : d+1 < l.length
  · have e : d < l.length - 1 := by omega
    simp [pop,D,h,e]
  · have e : ¬ d < l.length - 1 := by omega
    simp [pop,D,h,e]

theorem push_root (l : List A) (b : A) :
    D (b::l) (D (b::l) (some 0)) = push (D l (some 0)) := by
  cases l <;> simp [D,push]

theorem pop_root (l : List A) (h : l.head? ≠ none) :
    pop (D l (some 0)) = some 0 := by
  cases l <;> simp_all [pop,D]

theorem bottom_root (l : List A) (h : l.head? = none) : Has l.tail none (some 0) := by
  simp [Has,List.head?_eq_none_iff.mp h]

theorem push_new (l : List A) (b : A) : Has (b::l) (some b) (some 0) := by
  simp [Has]

theorem push_old (l : List A) (b : A) : Has (b::l) l.head? (D (b::l) (some 0)) := by
  simp [D,Has,List.head?_eq_getElem?]

theorem push_digit {l : List A} (b : A) {a : Option A} {d : ℕ}
    (h : Has l a (some (d+1))) : Has (b::l) a (push (some (d+1))) := by
  simpa [Has,push] using h

theorem pop_digit {l : List A} {a : Option A} {d : ℕ}
    (h : Has l a (some (d+1))) : Has l.tail a (pop (some (d+1))) := by
  obtain ⟨h1,h2⟩ := h (d+1) rfl
  intro e he
  have : d = e := Option.some.inj he
  subst e
  exact ⟨by simp only [List.length_tail]; omega, by simpa using h2⟩

/-- On each used side of any assigned slot the new word is either a
cons or a tail. This formulation also permits right-only read-back. -/
structure Transport (s t : List A) (F : Coord → Coord) : Prop where
  shift : ∀ d, D t (F (some (d+1))) = F (D s (some (d+1)))
  keep : ∀ d a, Has s a (some (d+1)) → Has t a (F (some (d+1)))
  off : F none = none
  zero : F (some 0) = none

theorem pushing (l : List A) (b : A) : Transport l (b::l) push :=
  ⟨push_shift l b,fun _ _ => push_digit b,rfl,rfl⟩

theorem popping (l : List A) : Transport l l.tail pop :=
  ⟨pop_shift l,fun _ _ => pop_digit,rfl,rfl⟩

theorem inactive (l t : List A) : Transport l t (fun _ => none) :=
  ⟨fun _ => rfl,fun _ _ _ _ h => by contradiction,rfl,rfl⟩

theorem instruction {Q : Type} (x : Config Q A) (b : Act Q A) :
    Transport (x.stack b.s) ((x.move b).stack b.s) pop ∧
    Transport (x.stack (!b.s)) ((x.move b).stack (!b.s)) push ∧
    Has ((x.move b).stack (!b.s)) (some b.b) (some 0) ∧
    Has ((x.move b).stack (!b.s)) (x.top (!b.s))
      (D ((x.move b).stack (!b.s)) (some 0)) ∧
    D ((x.move b).stack (!b.s)) (D ((x.move b).stack (!b.s)) (some 0)) =
      push (D (x.stack (!b.s)) (some 0)) ∧
    (x.top b.s = none → Has ((x.move b).stack b.s) none (some 0)) ∧
    (x.top b.s ≠ none → pop (D (x.stack b.s) (some 0)) = some 0) := by
  simp only [Config.move, if_true, Bool.not_eq_self, if_false, Config.top]
  exact ⟨popping _,pushing _ _,push_new _ _,push_old _ _,push_root _ _,
    bottom_root _,pop_root _⟩

theorem readback (a : A) (t : ℕ) :
    Transport (List.replicate (t+1) a) (List.replicate t a) pop ∧
    pop (D (List.replicate (t+1) a) (some 0)) = some 0 := by
  rw [List.replicate_succ]
  exact ⟨popping _,pop_root _ (by simp)⟩

end Amplify.Fixed.Digit
