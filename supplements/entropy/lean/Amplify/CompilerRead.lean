import Amplify.CompilerRaw
import Amplify.Good

/-! Interpretation of encoded rows as Shannon tests. -/
noncomputable section
namespace Amplify.Raw

variable {L : Type} [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {v : ℕ → L} {ε : ℝ}

theorem forall_flags (P : Bool → Prop) : (∀ i ∈ flags, P i) ↔ ∀ i, P i := by
  exact ⟨fun h i => h i (by cases i <;> simp [flags]), fun h i _ => h i⟩

theorem forall_cols (P : Col → Prop) : (∀ j ∈ cols, P j) ↔ ∀ j, P j := by
  exact ⟨fun h j => h j (by fin_cases j <;> simp [cols]), fun h j _ => h j⟩

def join (v : ℕ → L) (l : List ℕ) : L := l.toFinset.sup v

theorem join_one (v : ℕ → L) (a : ℕ) : join v [a] = v a := by simp [join]

theorem join_two (v : ℕ → L) (a b : ℕ) : join v [a,b] = v a ⊔ v b := by simp [join]

theorem join_three (v : ℕ → L) (a b c : ℕ) :
    join v [a,b,c] = v a ⊔ v b ⊔ v c := by simp [join, sup_assoc]

theorem join_append (v : ℕ → L) (l r : List ℕ) :
    join v (l ++ r) = join v l ⊔ join v r := by
  rw [join, List.toFinset_append, Finset.sup_union]
  rfl

def value (H : L → ℝ) (v : ℕ → L) (r : Row) : ℝ := Compiler.value H v (readRow r)

theorem fd_val (H : L → ℝ) (v : ℕ → L) (a b : List ℕ) :
    value H v (fd a b) = condH H (join v a) (join v b) :=
  Compiler.value_fd H v _ _

theorem mi_val (H : L → ℝ) (v : ℕ → L) (a b : List ℕ) :
    value H v (mutualInfo a b) = mi H (join v a) (join v b) :=
  Compiler.value_mutual H v _ _

theorem triple_val (H : L → ℝ) (v : ℕ → L) (a b c : List ℕ) :
    value H v (triple a b c) =
      H (join v a) + H (join v b) + H (join v c) - H (join v a ⊔ join v b ⊔ join v c) :=
  Compiler.value_triple H v _ _ _

def ok (H : L → ℝ) (v : ℕ → L) (ε : ℝ) (l : Rows) : Prop :=
  ∀ t ∈ l, value H v t ≤ ε

theorem ok_iff (l : Rows) :
    ok H v ε l ↔ Compiler.covered H v ε (l.map readRow) :=
  by simp only [ok,Compiler.covered,List.forall_mem_map,value]

theorem ok_append (l r : Rows) : ok H v ε (l ++ r) ↔ ok H v ε l ∧ ok H v ε r :=
  List.forall_mem_append

theorem ok_cons (t : Row) (l : Rows) :
    ok H v ε (t::l) ↔ value H v t ≤ ε ∧ ok H v ε l := List.forall_mem_cons

theorem ok_empty : ok H v ε [] := by simp [ok]

theorem ok_if (p : Prop) [Decidable p] (l : Rows) :
    ok H v ε (if p then l else []) ↔ (p → ok H v ε l) := by
  by_cases hp : p <;> simp [hp,ok_empty]

theorem ok_each {β : Type} (f : β → Rows) (l : List β) :
    ok H v ε (l.flatMap f) ↔ ∀ b ∈ l, ok H v ε (f b) := List.forall_mem_flatMap

theorem ok_map {β : Type} (f : β → Row) (l : List β) :
    ok H v ε (l.map f) ↔ ∀ b ∈ l, value H v (f b) ≤ ε := List.forall_mem_map

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

theorem get_guard (r : Guard (Q x) A) (i : Bool) :
    get (encodeGuard p x r) i = (r.2 i).map p.encodeA := by cases i <;> rfl

def unpack (v : ℕ → L) : Template (Q x) A L := v ∘ encodeLabel p x

theorem bridges_spec (z i : Bool) : ok H v ε (bridges z i) ↔
    BridgeOK H ε (site (unpack p x v) z) (site (unpack p x v) (!z))
      (edge (unpack p x v) z) i := by
  simp only [bridges, ok_append, ok_map, forall_cols, fd_val, join_append, join_one]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.d,h.l⟩⟩

theorem roots_spec (z : Bool) (r : Guard (Q x) A) (a : Act (Q x) A) (c : Col) :
    ok H v ε (roots z (encodeGuard p x r) (encodeAct p x a) c) ↔
      RootOK H ε (site (unpack p x v) z) (site (unpack p x v) (!z))
        (edge (unpack p x v) z) (edge (unpack p x v) (!z)) r a c := by
  simp only [roots, ok_cons, ok_append, ok_if, ok_empty, and_true, get_guard,
    Option.map_eq_none_iff, ne_eq, mi_val, fd_val, source, both, checks, allFrames, bothD,
    join_append, join_one, join_two, join_three]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  · intro h
    exact ⟨h.jointMI,h.jointFD,h.decode,h.state,h.newTop,h.oldTop,h.firstD,
      h.emptyPop,h.nonemptyPop⟩

theorem pushes_spec (z : Bool) (r : Guard (Q x) A) (a : Act (Q x) A) (c : Col) :
    ok H v ε (pushes z (encodeGuard p x r) (encodeAct p x a) c) ↔
      PushOK H ε (site (unpack p x v) z) (site (unpack p x v) (!z))
        (edge (unpack p x v) z) r a c := by
  simp only [pushes, ok_cons, ok_empty, and_true, fd_val, both, checks, bothD,
    join_append, join_one, join_two, join_three]
  rfl

theorem initial_spec (v : ℕ → L) (H : L → ℝ) :
    Compiler.total H v ((initial (p.init x)).map readRow) = seed (M x) (unpack p x v) H := by
  have he (r : Row) : Compiler.value H v (readRow r) = value H v r := rfl
  simp only [Compiler.total, initial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, seed, Fin.sum_univ_three, he, fd_val, checks, join_one, join_three, p.init_spec,
    add_assoc]
  rfl

end Amplify.Raw
