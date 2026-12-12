import Amplify.IndexBinary

/-! A concrete bit-vector message alphabet by transport of both the sender
and the local decoding functions. -/
noncomputable section
namespace Amplify.Index
open Classical
variable {V A B A' : Type} {G : Graph V}

def Code.rename (c : Code G A B) (e : A' ≃ A) : Code G A' B where
  send x := c.send (fun i => e (x i))
  recv i b u := e.symm (c.recv i b (fun j => e (u j)))
  ok x i := by
    exact (congrArg e.symm (c.ok (fun i => e (x i)) i)).trans (e.symm_apply_apply _)

abbrev Bits (t : ℕ) := Fin t → Fin 2
variable [Fintype V]

theorem saves_iff_bits (G : Graph V) (r : ℕ) :
    Saves G r ↔ ∃ (t : ℕ) (B : Type) (_ : Fintype B), 0 < t ∧
      Nonempty (Code G (Bits t) B) ∧
      Fintype.card B * (2 ^ t) ^ r < (2 ^ t) ^ Fintype.card V := by
  constructor
  · intro h
    obtain ⟨A,B,fa,ga,fb,t,tp,card,⟨c⟩,lt⟩ := (saves_iff_binary G r).mp h
    let e : Bits t ≃ A := Fintype.equivOfCardEq (by simp [Bits,card])
    refine ⟨t,B,fb,tp,⟨c.rename e⟩,?_⟩
    rw [Fintype.card_fun,card] at lt
    exact lt
  · rintro ⟨t,B,fb,_,c,lt⟩
    refine ⟨Bits t,B,inferInstance,inferInstance,fb,c,?_⟩
    simpa [Bits,Fintype.card_fun] using lt

end Amplify.Index
