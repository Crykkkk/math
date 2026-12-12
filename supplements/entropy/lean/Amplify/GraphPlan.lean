import Amplify.GraphPair

/-! Compile the common-block plans into actual CQ syntax. A joined pair
shares precisely the coordinates of one subset. -/
noncomputable section
namespace Amplify.Graph.Query
open Classical CQ Spine Anchor
variable {ι D : Type} [Fintype ι] (M : List (Finset ι))

def joined (S : Finset ι) : CQ.Query ι :=
  ⟨ι ⊕ Outside S, inferInstance,
   (oneBlock M).body.map (Atom.rename (Sum.inl : ι → ι ⊕ Outside S)) ++
   (oneBlock M).body.map (Atom.rename (Rooted.fill S Sum.inl Sum.inr))⟩

theorem block_term (db : DB ι D) (x : ι → D) :
    (oneBlock M).term db x = block db M x := by
  simp only [CQ.Query.term,oneBlock,List.map_cons,List.map_map,List.prod_cons]
  rfl

theorem joined_term (S : Finset ι) (db : DB ι D) (x : ι ⊕ Outside S → D) :
    (joined M S).term db x =
      block db M (x ∘ Sum.inl) * block db M (Rooted.fill S (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
  have h : x ∘ Rooted.fill S Sum.inl Sum.inr =
      Rooted.fill S (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    funext i; simp only [Function.comp_apply,Rooted.fill]; split <;> rfl
  rw [← h,← block_term,← block_term]
  simp only [CQ.Query.term,joined,List.map_append,List.map_map,List.prod_append,
    Function.comp_def,Atom.weight_rename]
  rfl

def piece : Op ι → CQ.Query ι
  | .idle => oneBlock M
  | .detach S => (oneBlock (M.erase S)).times (oneLeaf 0 S)
  | .join S => joined M S

def plan : Plan ι → CQ.Query ι
  | [] => CQ.Query.unit ι
  | p::l => (piece M p).times (plan l)

variable [Fintype D] (db : DB ι D)

theorem eval_joined (S : Finset ι) :
    (joined M S).eval db = one db M (.join S) := by
  let e : ((ι → D) × (Outside S → D)) ≃ ((joined M S).Var → D) :=
    (Equiv.sumArrowEquivProdArrow ι (Outside S) D).symm
  unfold CQ.Query.eval
  rw [← e.sum_comp ((joined M S).term db),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [joined_term]
  change (∑ y, block db M x * block db M (Rooted.fill S x y)) =
      star (full db M) [S] x
  rw [← Finset.mul_sum,Rooted.sum_fill,star_cons,star_nil,mul_comm]
  rfl

theorem eval_piece (p : Op ι) : (piece M p).eval db = one db M p := by
  cases p with
  | idle => exact eval_oneBlock db M
  | join S => exact eval_joined M db S
  | detach S =>
    rw [piece,CQ.Query.eval_times,eval_oneBlock,eval_oneLeaf]
    simp [one]

theorem eval_plan (p : Plan ι) : (plan M p).eval db = run db M p := by
  induction p with
  | nil => simp [plan,run,CQ.Query.eval_unit]
  | cons a p ih => rw [plan,CQ.Query.eval_times,eval_piece,ih]; rfl

variable (q a b c : CQ.Query ι)

theorem four_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hq : q.Safe ∧ Nonempty q.Var) (ha : a.Safe ∧ Nonempty a.Var)
    (hb : b.Safe ∧ Nonempty b.Var) (hc : c.Safe ∧ Nonempty c.Var) :
    Holds (diagram q).raw (diagram a).raw (diagram b).raw (diagram c).raw m n ↔
    ∀ {Z : Type} [Fintype Z] (d : DB ι Z), Cmp m n (q.eval d) (a.eval d) (b.eval d) (c.eval d) := by
  rw [Diagram.four_graphs _ _ _ _ hm hn (proper _ hq.1 hq.2)
    (proper _ ha.1 ha.2) (proper _ hb.1 hb.2) (proper _ hc.1 hc.2)]
  constructor
  · intro h Z _ d
    have e := h (writeDB d)
    rw [eval,eval,eval,eval,read_write] at e
    exact e
  · intro h Z _ w
    rw [eval,eval,eval,eval]
    exact h _

end Amplify.Graph.Query
