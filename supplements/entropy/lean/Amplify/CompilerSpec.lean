import Amplify.CompilerRead
import Amplify.CompilerEnum

/-! Exact correspondence between the finite raw row generator and the
typed local hypotheses, for arbitrary semilattice-valued observations. -/
noncomputable section
namespace Amplify.Raw

variable {L : Type} [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {v : ℕ → L} {ε : ℝ}
variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M) (x : α)

theorem forall_coords (z : Bool) (P : ℕ → Prop) :
    (∀ n ∈ coords z (p.qs x) (tops p.alph) (guards (p.qs x) (tops p.alph)), P n) ↔
    ∀ k : SiteKey (Q x) A, P (encodeLabel p x (z,.inl k)) := by
  simp only [coords, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, forall_cols, forall_flags, forall_guards p x, forall_qs p x,
    forall_tops p, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · intro h k
    cases k with
    | frame j => exact (h j).1
    | state j q => exact (h j).2.1 q
    | digit j i a => exact ((h j).2.2.1 i).2 a
    | aux j i => exact ((h j).2.2.1 i).1
    | w r j => exact ((h j).2.2.2 r).1
    | p r j i =>
      cases i
      · exact ((h j).2.2.2 r).2.1
      · exact ((h j).2.2.2 r).2.2
  · intro h j
    exact ⟨h (.frame j),fun q => h (.state j q),
      fun i => ⟨h (.aux j i),fun a => h (.digit j i a)⟩,
      fun r => ⟨h (.w r j), h (.p r j false), h (.p r j true)⟩⟩

theorem tails_spec (z : Bool) (r : Guard (Q x) A) (c : Col) (i : Bool) :
    ok H v ε (tails z (encodeGuard p x r) c i (tops p.alph)) ↔
    TailOK H ε (site (unpack p x v) z) (site (unpack p x v) (!z))
      (edge (unpack p x v) z) r c i := by
  simp only [tails, ok_cons, ok_append, ok_map, ok_empty, and_true, forall_tops p,
    fd_val, mi_val, bothL, bothR, bothD, source, allFrames, join_append, join_one,
    join_two, join_three]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  · intro h
    exact ⟨h.maskMI,h.maskFD,h.digit,h.d⟩

variable [∀ x, Fintype (Q x)] [Fintype A]

theorem join_coords (v : ℕ → L) (z : Bool) :
    join v (coords z (p.qs x) (tops p.alph) (guards (p.qs x) (tops p.alph))) =
      packet (site (unpack p x v) z) := by
  apply eq_of_forall_ge_iff
  intro b
  rw [join, packet, Finset.sup_le_iff, Finset.sup_le_iff]
  simp only [List.mem_toFinset, Finset.mem_univ, forall_true_left, forall_coords p x]
  rfl

theorem singles_spec (z : Bool) :
    ok H v ε (singles z (p.qs x) (tops p.alph) (guards (p.qs x) (tops p.alph))) ↔
    SiteOK H ε (site (unpack p x v) z) := by
  simp only [singles, ok_cons, ok_append, ok_each, ok_map, forall_qs p x, forall_tops p,
    forall_cols, forall_flags, triple_val, fd_val, allFrames, join_coords p x, join_one, join_three]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩
  · intro h
    exact ⟨h.tc,h.all,h.state,h.digit,h.aux⟩

theorem tests_spec : Compiler.covered H v ε ((tests p x).map readRow) ↔
    Good (M x) (unpack p x v) H ε := by
  rw [← ok_iff]
  simp only [tests, rowSet, ok_cons, ok_append, ok_each, forall_flags, forall_cols,
    forall_commands p x, mi_val, join_coords p x, singles_spec p x, bridges_spec p x,
    roots_spec p x, pushes_spec p x, tails_spec p x]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,fun z r a c ha => (d z r a ha c).1,
      fun z r a c ha => (d z r a ha c).2.1,fun z r a c i ha => (d z r a ha c).2.2 i⟩
  · intro h
    exact ⟨h.indep,h.single,h.bridge,fun z r a ha c =>
      ⟨h.root z r a c ha,h.push z r a c ha,fun i => h.tail z r a c i ha⟩⟩

end Amplify.Raw
