import Amplify.CQCodeLabels

/-! Passing between list-argument databases and the finite typed schema.
The list of labels need not be duplicate-free. -/

namespace Amplify.CQ.Code
open Classical

variable {xs : List ℕ} {D : Type}

abbrev Row (xs : List ℕ) (D : Type) :=
  (Idx xs → D) ⊕ (Σ S : Finset (Idx xs), S → D)

def pack : Row xs D → ℕ × List D
  | .inl x => (0,xs.attach.map x)
  | .inr ⟨S,x⟩ => (relName (positions S), (order S).map x)

theorem pack_injective : Function.Injective (@pack xs D) := by
  intro u v h
  rcases u with x | ⟨S,x⟩ <;> rcases v with y | ⟨T,y⟩
  · have he : xs.attach.map x = xs.attach.map y := (Prod.mk.inj h).2
    have hf : x = y := funext fun i => List.map_inj_left.mp he i (List.mem_attach _ _)
    rw [hf]
  · exact False.elim (Nat.succ_ne_zero _ (Prod.mk.inj h).1.symm)
  · exact False.elim (Nat.succ_ne_zero _ (Prod.mk.inj h).1)
  · have he : S = T := positions_injective (relName_injective (Prod.mk.inj h).1)
    subst T
    have hm : (order S).map x = (order S).map y := (Prod.mk.inj h).2
    have hf : x = y := funext fun i => List.map_inj_left.mp hm i (mem_order _ _)
    rw [hf]

def decodeDB (xs : List ℕ) (d : Data D) : DB (Idx xs) D where
  R x := d.weight 0 (xs.attach.map x)
  U S x := d.weight (relName (positions S)) ((order S).map x)

def fetch (d : DB (Idx xs) D) : Row xs D → ℕ
  | .inl x => d.R x
  | .inr ⟨S,x⟩ => d.U S x

variable [Fintype D]

noncomputable def encodeDB (d : DB (Idx xs) D) : Data D where
  weight r t := if h : ∃ u : Row xs D, pack u = (r,t) then fetch d h.choose else 0
  finite := by
    refine (Set.finite_range (@pack xs D)).subset ?_
    rintro ⟨r,t⟩ h
    change (if h : ∃ u : Row xs D, pack u = (r,t) then fetch d h.choose else 0) ≠ 0 at h
    by_contra hn
    exact h (dif_neg hn)

theorem encode_pack (d : DB (Idx xs) D) (u : Row xs D) :
    (encodeDB d).weight (pack u).1 (pack u).2 = fetch d u := by
  have h : ∃ v : Row xs D, pack v = ((pack u).1,(pack u).2) := ⟨u,rfl⟩
  simp only [encodeDB, dif_pos h]
  exact congrArg (fetch d) (pack_injective h.choose_spec)

theorem encode_isSet {d : DB (Idx xs) D} (h : CQ.IsSet d) : IsSet (encodeDB d) := by
  intro r t
  simp only [encodeDB]
  split
  · have hf : ∀ u : Row xs D, fetch d u ≤ 1 := by
      rintro (x | ⟨S,x⟩)
      · exact h.1 x
      · exact h.2 S x
    exact hf _
  · exact Nat.zero_le _

theorem decode_encode (d : DB (Idx xs) D) : decodeDB xs (encodeDB d) = d := by
  cases d with
  | mk r u =>
    unfold decodeDB
    congr 1
    · funext x
      exact encode_pack ⟨r,u⟩ (.inl x)
    · funext S x
      exact encode_pack ⟨r,u⟩ (.inr ⟨S,x⟩)

end Amplify.CQ.Code
