import Amplify.IndexCost

/-! Exact integer packing for a finite support with conditional payload
indices. The code uses k+1 copies of that support. -/
noncomputable section
namespace Amplify.Index.Costs
open Classical
variable {I J U B : Type} [Fintype J] {k : ℕ} (C : Costs I J k)

structure Tags (C : Costs I J k) (U B : Type) where
  x : U → I → B
  inj : Function.Injective x
  d : J → ℕ
  dp : ∀ j, 0 < d j
  label : ∀ j, U → Fin (d j)
  read : ∀ j a b, label j a = label j b →
    (∀ i ∈ C.given j, x a i = x b i) → ∀ i ∈ C.want j, x a i = x b i

namespace Tags
variable {C} (T : Tags C U B)
variable {n : ℕ} [NeZero n] (a : J → ℕ) (pa : ∀ j, 0 < a j)
  (fac : ∀ j, a j * T.d j = n)

abbrev Alpha (n k : ℕ) := Fin (k+1) → Fin n
abbrev Mark (T : Tags C U B) (j : J) := Fin (k+1) → Fin (T.d j)
abbrev Fillers (T : Tags C U B) (a : J → ℕ) :=
  ∀ j : J, (Slot k → Fin (a j)) × T.Mark j
abbrev State (T : Tags C U B) (a : J → ℕ) := (Fin (k+1) → U) × T.Fillers a

def defaultMark (j : J) : T.Mark j := fun _ => ⟨0,T.dp j⟩

def part (z : T.State a) (j : J) (b : Slot k) : Fin (a j) × T.Mark j :=
  ((z.2 j).1 b, if b = 0 then (z.2 j).2 else T.defaultMark j)

def packet (z : T.State a) (j : J) (b : Slot k) :
    (Fin (k+1) → Fin (a j)) × T.Mark j :=
  (fun i => (z.2 j).1 ((skip b).symm i).val,
   if b = 0 then (fun i => T.label j (z.1 i)) else (z.2 j).2)

theorem packet_part (z z' : T.State a) (j : J) (b c : Slot k) (ne : c ≠ b)
    (h : T.packet a z j b = T.packet a z' j b) : T.part a z j c = T.part a z' j c := by
  let y : ↥(Finset.univ.erase b) := ⟨c,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  have h1 := congrFun (congrArg Prod.fst h) (skip b y)
  simp only [packet,Equiv.symm_apply_apply] at h1
  apply Prod.ext h1
  by_cases e : c = 0
  · subst c
    have nb : b ≠ 0 := ne.symm
    simpa [part,packet,nb] using congrArg Prod.snd h
  · simp [part,e]

variable (e : B ↪ Fin n)
  (u : ∀ j, (Fin (a j) × T.Mark j) ↪ Alpha n k)
  (w : ∀ j, ((Fin (k+1) → Fin (a j)) × T.Mark j) ↪ Alpha n k)

def originals (z : T.State a) : Original I J k → Alpha n k
  | .inl i => fun t => e (T.x (z.1 t) i)
  | .inr (j,b) => u j (T.part a z j b)

def channels (z : T.State a) (p : Fill J k) : Alpha n k :=
  w p.1 (T.packet a z p.1 p.2)

omit [NeZero n] in
theorem originals_injective : Function.Injective (T.originals a e u) := by
  intro z z' h
  apply Prod.ext
  · exact funext fun t => T.inj (funext fun i =>
      e.injective (congrFun (congrFun h (.inl i)) t))
  · funext j
    have h1 (b : Slot k) : T.part a z j b = T.part a z' j b :=
      (u j).injective (congrFun h (.inr (j,b)))
    exact Prod.ext (funext fun b => congrArg Prod.fst (h1 b))
      (by simpa [part] using congrArg Prod.snd (h1 0))

def send (x : Original I J k → Alpha n k) : Fill J k → Alpha n k :=
  if h : ∃ z, T.originals a e u z = x then T.channels a w h.choose else 0

theorem send_at (z : T.State a) : T.send a e u w (T.originals a e u z) = T.channels a w z := by
  have h : ∃ z', T.originals a e u z' = T.originals a e u z := ⟨z,rfl⟩
  rw [send,dif_pos h,T.originals_injective a e u h.choose_spec]

variable [Fintype U]
theorem group_free : Lift.GroupFree C.routes
    (Finset.univ.image (T.originals a e u)) (T.send a e u w) := by
  intro x hx y hy
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z',_,rfl⟩ := Finset.mem_image.mp hy
  have firstEq (j : J) (b : Slot k)
      (h : ∀ q ∈ C.channel j b,
        Lift.flatten (T.originals a e u z) (T.send a e u w (T.originals a e u z)) q =
        Lift.flatten (T.originals a e u z') (T.send a e u w (T.originals a e u z')) q) :
      T.packet a z j b = T.packet a z' j b := by
    have t := h (.inr (j,b)) (by simp [channel])
    rw [send_at,send_at] at t
    exact (w j).injective t
  rintro (i | ⟨j,b⟩) f h
  · let j := ((C.first i).symm f).val
    have hi : i ∈ C.want j := (Finset.mem_filter.mp ((C.first i).symm f).property).2
    have tp := firstEq j 0 h
    have tg : (fun t => T.label j (z.1 t)) = (fun t => T.label j (z'.1 t)) := by
      simpa [packet] using congrArg Prod.snd tp
    funext t
    apply congrArg e
    refine T.read j _ _ (congrFun tg t) ?_ i hi
    intro i' hi'
    have d := h (.inl (.inl i')) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hi'))
    exact e.injective (congrFun d t)
  · let c := ((skip b).symm f).val
    have ne : b ≠ c := (Finset.mem_erase.mp ((skip b).symm f).property).1.symm
    exact congrArg (u j) (T.packet_part a z z' j c b ne (firstEq j c h))

include fac in
omit [NeZero n] in
theorem state_card :
    Fintype.card (T.State a) = Fintype.card U ^ (k+1) *
      ((∏ j, a j) * (n^(k+1))^Fintype.card J) := by
  have p (j : J) : Fintype.card ((Slot k → Fin (a j)) × T.Mark j) =
      a j * n ^ (k+1) := by
    simp only [Fintype.card_prod, Mark, Slot, Fintype.card_fun, Fintype.card_fin]
    rw [← fac j,mul_pow,pow_succ (a j) (k+1)]
    ring
  unfold State Fillers
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_pi]
  simp only [p,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

include fac pa in
omit [NeZero n] [Fintype U] pa in
theorem embed :
    (∀ j, Nonempty ((Fin (a j) × T.Mark j) ↪ Alpha n k)) ∧
    (∀ j, Nonempty (((Fin (k+1) → Fin (a j)) × T.Mark j) ↪ Alpha n k)) := by
  constructor
  · intro j
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod,Mark,Alpha,Fintype.card_fun,Fintype.card_fin]
    rw [← fac j,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  · intro j
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod,Mark,Alpha,Fintype.card_fun,Fintype.card_fin]
    rw [← fac j,mul_pow]

include fac pa in
theorem big {r : ℕ} (ar : r * (k+1) = Fintype.card J * (k+2))
    (win : ∏ j, T.d j < Fintype.card U ^ (k+1)) :
    Fintype.card (Alpha n k) ^ r < Fintype.card (T.State a) := by
  have hn : 0 < n := NeZero.pos n
  have ha : 0 < ∏ j, a j := Finset.prod_pos fun j _ => pa j
  have eq : (∏ j, T.d j) * ∏ j, a j = n ^ Fintype.card J := by
    rw [mul_comm,← Finset.prod_mul_distrib]
    simp [fac]
  unfold Alpha
  rw [T.state_card a fac,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  calc
    _ = (∏ j, T.d j) * ((∏ j, a j) * (n^(k+1))^Fintype.card J) := by
      rw [← mul_assoc,eq,← pow_mul,← pow_mul,← pow_add,Nat.mul_comm (k+1) r,ar]
      congr 1
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_right win (by positivity)

variable [Fintype I] [Fintype B] [Nonempty B]

theorem saves {r : ℕ} (ar : r * (k+1) = Fintype.card J * (k+2))
    (win : ∏ j, T.d j < Fintype.card U ^ (k+1)) :
    Saves C.net (r + k * Fintype.card (Original I J k)) := by
  let n := Fintype.card B * ∏ j, T.d j
  have dp : 0 < ∏ j, T.d j := Finset.prod_pos fun j _ => T.dp j
  have np : 0 < n := Nat.mul_pos Fintype.card_pos dp
  letI : NeZero n := ⟨np.ne'⟩
  let a := fun j => n / T.d j
  have fac (j) : a j * T.d j = n :=
    Nat.div_mul_cancel (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem T.d (Finset.mem_univ j)) _)
  have pa (j) : 0 < a j := Nat.pos_of_ne_zero fun z => by
    have h := fac j; rw [z,zero_mul] at h; exact np.ne' h.symm
  have es : Fintype.card B ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ dp
  let e := (Function.Embedding.nonempty_of_card_le es).some
  have emb := T.embed a fac
  let u := fun j => (emb.1 j).some
  let w := fun j => (emb.2 j).some
  apply Lift.lift_saves (T.group_free a e u w)
  refine lt_of_lt_of_eq (T.big a pa fac ar win) ?_
  letI : DecidableEq (Original I J k → Alpha n k) := fun x y => Classical.propDecidable (x = y)
  exact ((Finset.card_image_of_injective Finset.univ
    (T.originals_injective a e u)).trans Finset.card_univ).symm

end Tags
end Amplify.Index.Costs
