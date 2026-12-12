import Amplify.IndexGroup

/-! Alphabet conversion for a strict saving. The message alphabet in the
resulting code has cardinality a positive power of two. -/
noncomputable section
namespace Amplify.Index
open Classical
variable {V A B : Type} {G : Graph V} {r : ℕ}

theorem power_two_pad {n : ℕ} (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ n < 2^t ∧ 2^t ≤ 2*n := by
  have h : ∃ t : ℕ, n < 2^t := ⟨n,Nat.lt_two_pow_self⟩
  have p : 0 < Nat.find h := (Nat.find_pos h).mpr (by simp; omega)
  refine ⟨Nat.find h,p,Nat.find_spec h,?_⟩
  have q := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  have e : 2^Nat.find h = 2 * 2^(Nat.find h-1) := by
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel p]
    rw [pow_succ,mul_comm]
  omega

theorem power_gap {n s : ℕ} (hn : 0 < n) (h : n^r < s) :
    ∃ b t : ℕ, 0 < t ∧ n^b < 2^t ∧ (2^t)^r < s^b := by
  have pp : 0 < (n:ℝ)^r := by positivity
  have l : 1 < (s:ℝ)/(n:ℝ)^r := (one_lt_div pp).mpr (by exact_mod_cast h)
  obtain ⟨b,lt⟩ := pow_unbounded_of_one_lt ((2:ℝ)^r) l
  rw [div_pow, lt_div_iff₀ (by positivity)] at lt
  have gap : 2^r * (n^r)^b < s^b := by exact_mod_cast lt
  obtain ⟨t,tp,lo,hi⟩ := power_two_pad (pow_pos hn b)
  refine ⟨b,t,tp,lo,(Nat.pow_le_pow_left hi r).trans_lt ?_⟩
  rw [mul_pow,pow_right_comm n b r]
  exact gap

theorem embed_free (e : A ↪ B) {S : Finset (V → A)} (f : Free G S) :
    Free G (S.image (fun x i => e (x i))) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  intro i h
  exact congrArg e (f ha hb i (fun j hj => e.injective (h j hj)))

variable [Fintype V]
def Binary (G : Graph V) (r : ℕ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : AddCommGroup A) (_ : Fintype B) (t : ℕ),
    0 < t ∧ Fintype.card A = 2^t ∧ Nonempty (Code G A B) ∧
    Fintype.card B * Fintype.card A ^ r < Fintype.card (V → A)

theorem binary_of_free [Fintype A] [AddCommGroup A] {S : Finset (V → A)}
    (f : Free G S) (large : Fintype.card A ^ r < S.card)
    {t : ℕ} (tp : 0 < t) (q : Fintype.card A = 2^t) : Binary G r := by
  have hp : 0 < Fintype.card A ^ r := by positivity
  have hl := Finset.card_le_univ S
  obtain ⟨b,bp,hm⟩ := coverSize_small hp large hl
  have ce : Fintype.card (V → Fin b → A) = Fintype.card (V → A) ^ b := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm b]
  let m := coverSize (Fintype.card (V → A)^b) (S.card^b)
  obtain ⟨w,h⟩ := translate_cover (copies S b) m (by
    rw [ce,copies_card]
    exact coverSize_ok (pow_pos (hp.trans large) _) (Nat.pow_le_pow_left hl b))
  refine ⟨Fin b → A, Fin m, inferInstance, inferInstance, inferInstance,t*b,Nat.mul_pos tp bp,
    ?_, code_of_cover (copies_free f b) w h, ?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,q,pow_mul]
  · rw [ce,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_right_comm _ b r]
    exact hm

theorem saves_iff_binary (G : Graph V) (r : ℕ) : Saves G r ↔ Binary G r := by
  constructor
  · intro h
    obtain ⟨A,fa,ga,S,f,lt⟩ := wins_of_saves h
    obtain ⟨b,t,tp,lo,hi⟩ := power_gap Fintype.card_pos lt
    have card : Fintype.card (Fin b → A) ≤ Fintype.card (Fin (2^t)) := by
      simpa [Fintype.card_fun] using lo.le
    let e := (Function.Embedding.nonempty_of_card_le card).some
    have fe := embed_free e (copies_free f b)
    apply binary_of_free fe _ tp (Fintype.card_fin _)
    have inj : Function.Injective (fun x : V → Fin b → A => fun i => e (x i)) :=
      fun _ _ eq => funext fun i => e.injective (congrFun eq i)
    letI : DecidableEq (V → Fin (2^t)) := fun x y => Classical.propDecidable (x = y)
    have eq := Finset.card_image_of_injective (copies S b) inj
    rw [Fintype.card_fin]
    refine hi.trans_eq ?_
    exact ((copies_card S b).symm.trans eq.symm)
  · rintro ⟨A,B,fa,ga,fb,_,_,_,c,h⟩
    exact ⟨A,B,fa,ga,fb,c,h⟩

end Amplify.Index
