import Amplify.IndexCover

/-! Actual single-unicast encoders and decoders. A gain of more than r symbols
means broadcast alphabet size strictly less than the ambient size divided
by the rth power of the message alphabet size. -/
noncomputable section
namespace Amplify.Index
open Classical

variable {V A B : Type}
abbrev Graph (V : Type) := V → Finset V
def Loopless (G : Graph V) := ∀ i, i ∉ G i

structure Code (G : Graph V) (A B : Type) where
  send : (V → A) → B
  recv : ∀ i, B → (↥(G i) → A) → A
  ok : ∀ x i, recv i (send x) (CQ.proj (G i) x) = x i

def Free (G : Graph V) (S : Finset (V → A)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
    ∀ i, (∀ j ∈ G i, x j = y j) → x i = y i

variable {G : Graph V}
def ofColor [Nonempty A] (f : (V → A) → B)
    (hf : ∀ x y, f x = f y → ∀ i, (∀ j ∈ G i, x j = y j) → x i = y i) :
    Code G A B where
  send := f
  recv i b u :=
    if h : ∃ x, f x = b ∧ CQ.proj (G i) x = u then h.choose i else Classical.arbitrary A
  ok x i := by
    have he : ∃ y, f y = f x ∧ CQ.proj (G i) y = CQ.proj (G i) x := ⟨x,rfl,rfl⟩
    rw [dif_pos he]
    exact hf _ _ he.choose_spec.1 i fun j hj => congrFun he.choose_spec.2 ⟨j,hj⟩

theorem code_fiber [Fintype V] [Fintype A] (C : Code G A B) (b : B) :
    Free G (Finset.univ.filter fun x => C.send x = b) := by
  intro x hx y hy i h
  have e : C.send x = C.send y :=
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have p : CQ.proj (G i) x = CQ.proj (G i) y := funext fun j => h j j.property
  exact (C.ok x i).symm.trans (by rw [e,p,C.ok])

theorem code_of_cover [AddCommGroup A] {S : Finset (V → A)} (hs : Free G S)
    (w : B → V → A) (hw : ∀ x, ∃ b, x - w b ∈ S) :
    Nonempty (Code G A B) := by
  choose f hf using hw
  refine ⟨ofColor f ?_⟩
  intro x y e i h
  have a := hf x
  rw [e] at a
  have d := hs a (hf y) i fun j hj => by simp [h j hj]
  exact sub_left_injective d

def copies (S : Finset (V → A)) (b : ℕ) : Finset (V → Fin b → A) :=
  (Fintype.piFinset (fun _ : Fin b => S)).image (fun f i j => f j i)

theorem copies_card (S : Finset (V → A)) (b : ℕ) :
    (copies S b).card = S.card ^ b := by
  unfold copies
  rw [Finset.card_image_of_injective _ (by
    intro f g h; exact funext fun j => funext fun i => congrFun (congrFun h i) j)]
  simp [Fintype.card_piFinset]

theorem copies_free {S : Finset (V → A)} (hs : Free G S) (b : ℕ) :
    Free G (copies S b) := by
  intro x hx y hy
  obtain ⟨x,hsx,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hsy,rfl⟩ := Finset.mem_image.mp hy
  intro i h
  exact funext fun j => hs (Fintype.mem_piFinset (t := fun _ : Fin b => S) (f := x) |>.mp hsx j)
    (Fintype.mem_piFinset (t := fun _ : Fin b => S) (f := y) |>.mp hsy j) i (fun a ha => congrFun (h a ha) j)

variable [Fintype V]

def Saves (G : Graph V) (r : ℕ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : AddCommGroup A) (_ : Fintype B),
    Nonempty (Code G A B) ∧ Fintype.card B * Fintype.card A ^ r < Fintype.card (V → A)

def Wins (G : Graph V) (r : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : AddCommGroup A) (S : Finset (V → A)),
    Free G S ∧ Fintype.card A ^ r < S.card

theorem wins_of_saves {r : ℕ} (hc : Saves G r) : Wins G r := by
  obtain ⟨A,B,fa,ga,fb,⟨C⟩,h⟩ := hc
  obtain ⟨b,hb⟩ := large_fiber Finset.univ C.send (Fintype.card A ^ r) (by simpa using h)
  exact ⟨A,fa,ga,_,code_fiber C b,hb⟩

theorem saves_of_wins {r : ℕ} (hw : Wins G r) : Saves G r := by
  obtain ⟨A,fa,ga,S,hS,hs⟩ := hw
  have hp : 0 < Fintype.card A ^ r := by positivity
  have hl := Finset.card_le_univ S
  obtain ⟨b,_,hm⟩ := coverSize_small hp hs hl
  have ce : Fintype.card (V → Fin b → A) = Fintype.card (V → A) ^ b := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm b]
  let m := coverSize (Fintype.card (V → A)^b) (S.card^b)
  obtain ⟨w,h⟩ := translate_cover (copies S b) m (by
    rw [ce, copies_card]
    exact coverSize_ok (pow_pos (hp.trans hs) _) (Nat.pow_le_pow_left hl b))
  refine ⟨Fin b → A, Fin m, inferInstance, inferInstance, inferInstance,
    code_of_cover (copies_free hS b) w h, ?_⟩
  rw [ce, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm b]
  rw [← pow_mul] at hm
  exact hm

theorem saves_iff (G : Graph V) (r : ℕ) : Saves G r ↔ Wins G r :=
  ⟨wins_of_saves, saves_of_wins⟩

end Amplify.Index
