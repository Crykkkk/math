import Amplify.GraphFour
import Amplify.QueryReduction

/-! The incidence encoding applied to actual finite Boolean conjunctive
queries over the full and auxiliary schema. -/
noncomputable section
namespace Amplify.Graph.Query
open Classical CQ Spine Anchor
variable {ι X D : Type} [Fintype ι]

abbrev Alphabet (ι : Type) := Option (Finset ι) ⊕ ι
abbrev width (ι : Type) [Fintype ι] := Fintype.card (Alphabet ι)

def idx (ι : Type) [Fintype ι] := Fintype.equivFin (Alphabet ι)

def rel : Atom ι X → Fin (width ι)
  | .full _ => idx ι (.inl none)
  | .aux S _ => idx ι (.inl (some S))

def args : Atom ι X → Alphabet ι → Option X
  | _, .inl _ => none
  | .full a, .inr i => some (a i)
  | .aux S a, .inr i => if h : i ∈ S then some (a ⟨i,h⟩) else none

def slots (a : Atom ι X) (j : Fin (width ι)) := args a ((idx ι).symm j)
def pack (a : Atom ι X) := (rel a,slots a)

theorem slot_at (a : Atom ι X) (i : ι) :
    slots a (idx ι (.inr i)) = args a (.inr i) := by simp [slots]

theorem pack_inj : Function.Injective (pack (ι:=ι) (X:=X)) := by
  intro a b h
  have er : rel a = rel b := congrArg Prod.fst h
  have es (i : ι) := congrFun (congrArg Prod.snd h) (idx ι (.inr i))
  simp only [pack,slot_at] at es
  cases a with
  | full a =>
    cases b with
    | full b =>
      have e : a = b := funext fun i => Option.some.inj (es i)
      rw [e]
    | aux S b => simp [rel] at er
  | aux S a =>
    cases b with
    | full b => simp [rel] at er
    | aux T b =>
      have e : S = T := by simpa [rel] using er
      subst T
      have e : a = b := by
        funext i
        simpa [args,i.property] using es i.val
      rw [e]

theorem rename_slots (x : X → D) (a : Atom ι X) :
    row x (slots a) = slots (a.rename x) := by
  funext j
  unfold row slots
  cases (idx ι).symm j with
  | inl => cases a <;> rfl
  | inr i =>
    cases a with
    | full => rfl
    | aux S f => by_cases h : i ∈ S <;> simp [args,Atom.rename,h]

def readDB (w : Table (width ι) D) : DB ι D where
  R x := w (rel (.full x)) (slots (.full x))
  U S x := w (rel (.aux S x)) (slots (.aux S x))

def writeDB (db : DB ι D) : Table (width ι) D :=
  fun t r => Function.extend pack (Atom.weight db id) (fun _ => 0) (t,r)

theorem read_write (db : DB ι D) : readDB (writeDB db) = db := by
  have h (a : Atom ι D) : writeDB db (rel a) (slots a) = Atom.weight db id a :=
    pack_inj.extend_apply _ _ a
  have e : (readDB (writeDB db)).R = db.R := funext fun x => h (.full x)
  have f : (readDB (writeDB db)).U = db.U := funext fun S => funext fun x => h (.aux S x)
  exact congrArg₂ DB.mk e f

theorem weight_eq (w : Table (width ι) D) (x : X → D) (a : Atom ι X) :
    w (rel a) (row x (slots a)) = Atom.weight (readDB w) x a := by
  rw [rename_slots]
  cases a <;> rfl

def diagram (q : CQ.Query ι) : Diagram (width ι) q.Var (Fin q.body.length) :=
  ⟨fun j => rel (q.body.get j),fun j => slots (q.body.get j)⟩

theorem eval [Fintype D] (q : CQ.Query ι) (w : Table (width ι) D) :
    (diagram q).eval w = q.eval (readDB w) := by
  unfold Diagram.eval CQ.Query.eval
  apply Finset.sum_congr rfl
  intro x _
  unfold diagram CQ.Query.term
  simp only [weight_eq]
  have e := List.map_ofFn q.body.get (Atom.weight (readDB w) x)
  rw [List.ofFn_get] at e
  rw [e,List.prod_ofFn]
  rfl

theorem proper (q : CQ.Query ι) (h : q.Safe) (v : Nonempty q.Var) :
    (diagram q).Proper := by
  have used (x : q.Var) : ∃ a i, (diagram q).inp a i = some x := by
    obtain ⟨a,ha,hu⟩ := h x
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
    refine ⟨j,?_⟩
    change ∃ i, slots (q.body.get j) i = _
    rw [hj]
    cases a with
    | full f =>
      obtain ⟨i,rfl⟩ := hu
      exact ⟨idx ι (.inr i),slot_at _ _⟩
    | aux S f =>
      obtain ⟨i,rfl⟩ := hu
      exact ⟨idx ι (.inr i.val),by rw [slot_at]; simp [args,i.property]⟩
  obtain ⟨x⟩ := v
  obtain ⟨a,_⟩ := used x
  exact ⟨⟨x⟩,⟨a⟩,used⟩

end Amplify.Graph.Query
