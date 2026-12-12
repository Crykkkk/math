import Amplify.Model
import Amplify.CQUniform

/-! At the *first* halt, the all-empty guard in each frame conceals
exactly the independent bit at the root of the empty path. -/
noncomputable section
namespace Amplify.Model
open Classical Obs

variable {Q A : Type} {τ : Tape Q A} {M : Machine Q A} {N : ℕ}

def oneBit (τ : Tape Q A) (b : Bit) : Vec τ :=
  build fun p s => if p = [] ∧ s = .root then b else 0

theorem oneBit_hidden (b : Bit) {P : Path → Slot → Prop} (h : P [] .root) :
    Supports P (oneBit τ b) := by
  intro p s n
  have ne : ¬ (p = [] ∧ s = .root) := by
    rintro ⟨rfl,rfl⟩
    exact n h
  simp [oneBit, ne]

def headBit (c : Col) (x : Sample τ) : Bit := get (x false c) [] .root

theorem headBit_value (c : Col) (b : Bit) :
    headBit (τ := τ) c (fun _ _ => oneBit τ b) = b := by
  simp [headBit, oneBit, Tape.valid]

theorem headBit_stable (c : Col) : CQ.Stable (headBit (τ := τ) c) := by
  intro x y d
  have h (u v : Sample τ) : headBit c u = headBit c v ↔ headBit c (u-v) = 0 := by
    simp [headBit, sub_eq_zero]
  rw [h, h x y, add_sub_add_right_eq_sub]

theorem headBit_entropy (c : Col) : H τ (read (headBit c)) = Real.log 2 := by
  have hw : CQ.imageWeight (headBit (τ := τ) c) = fun _ => 1 := by
    funext b
    exact if_pos ⟨_,headBit_value c b⟩
  rw [H, CQ.stable_entropy (headBit_stable c), hw]
  simp [CQ.count, Bit]

theorem headBit_indep (M : Machine Q A) (N : ℕ) (c : Col) :
    mi (H (tape M N)) (read (headBit c)) (test (U (tape M N) M false) M.start.guard c) = 0 := by
  have ha : Stable (read (headBit (τ := tape M N) c)) := headBit_stable c
  have hb : Stable (test (U (tape M N) M false) M.start.guard c) :=
    ((u_stable M false (.state c _)).sup (u_stable M false (.digit c false _))).sup
      (u_stable M false (.digit c true _))
  apply zero_mi ha hb
  intro y
  let b := headBit c y
  refine ⟨fun _ _ => oneBit (tape M N) b, headBit_value _ _, ?_⟩
  simp only [test, rel_sup, rel_state, rel_digit, Pi.zero_apply, sub_zero]
  exact ⟨⟨oneBit_hidden _ ⟨rfl,rfl⟩, oneBit_hidden _ rfl⟩, oneBit_hidden _ rfl⟩

/-- Every noninitial configuration through the first halt has a nonempty stack. -/
theorem empty_guard_time
    (live : ∀ t < N, M.action (M.run t).guard ≠ none)
    (n : ℕ) (hn : n ≤ N)
    (he : ∀ i, ((M.run n).stack i)[0]? = none) : n = 0 := by
  cases n with
  | zero => rfl
  | succ t =>
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (live t hn)
    have bad := he (!a.s)
    simp [M.run_step t a ha, Config.move] at bad

theorem initial_frame (live : ∀ t < N, M.action (M.run t).guard ≠ none)
    (c : Col) :
    U (tape M N) M false (.frame c) =
      read (headBit c) ⊔ test (U (tape M N) M false) M.start.guard c := by
  apply Obs.ext
  intro x y
  rw [rel_frame, rel_sup, rel_read]
  constructor
  · intro he
    refine ⟨by simp [headBit,he], ?_⟩
    simp only [test, rel_sup, rel_local, localVal, he, and_self]
  · rintro ⟨hb,hg⟩
    simp only [test,rel_sup,rel_state,rel_digit] at hg
    have hd : ∀ i, Supports (Digit (tape M N) i none) (x false c - y false c) := by
      intro i
      cases i
      · exact hg.1.2
      · exact hg.2
    have ht := guard_of hg.1.1 (a := fun _ => none) hd
    apply vec_ext
    intro p s hs
    by_cases h : Enabled (tape M N) M.start.guard.1 (fun _ => none) p s
    · obtain ⟨rfl,_,he⟩ := h
      have h0 := empty_guard_time live p.length hs he
      rw [List.length_eq_zero_iff.mp h0]
      exact hb
    · exact sub_eq_zero.mp (by rw [← get_sub]; exact ht p s h)

theorem initial_exact (live : ∀ t < N, M.action (M.run t).guard ≠ none) :
    seed M (model (tape M N) M) (H (tape M N)) = 3 * Real.log 2 := by
  have hc (c : Col) : condH (H (tape M N)) (U (tape M N) M false (.frame c))
      (test (U (tape M N) M false) M.start.guard c) = Real.log 2 := by
    rw [condH, initial_frame live, sup_assoc, sup_idem]
    have e := headBit_indep M N c
    rw [mi, headBit_entropy] at e
    linarith only [e]
  unfold seed
  simp only [Fin.sum_univ_three, hc]
  ring

theorem halting_exact [Fintype Q] [Fintype A] (h : M.Stops) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : AddCommGroup Ω) (v : Template Q A (Obs Ω)),
      Good M v (Law.uniform Ω).H 0 ∧ seed M v (Law.uniform Ω).H = 3 * Real.log 2 ∧
        ∀ l x y d, Obs.rel (v l) (x+d) (y+d) ↔ Obs.rel (v l) x y := by
  unfold Machine.Stops at h
  exact ⟨Sample (tape M (Nat.find h)), inferInstance, inferInstance,
    model (tape M (Nat.find h)) M, good (Nat.find_spec h),
    initial_exact (fun _ lt => Nat.find_min h lt), model_stable M⟩

end Amplify.Model
