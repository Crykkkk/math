import Amplify.FixImplModel
import Amplify.FixImplPositive

/-! Exact boundary dimensions. The visible auxiliary summands of each
frame cancel from every conditional entropy. -/
noncomputable section
namespace Amplify.Fixed.Impl.Routes
open Classical Finset Rect
open Amplify.Model (Slot atDepth Tail)
variable {Q A : Type} {M : Machine Q A} {a : A} {n : ℕ}

variable (R : Routes M a n)

def rootVec (v : R.V) : R.Index :=
  .inr (.inr ⟨(v,.root),by simp [valid]⟩)

theorem rootVec_inj : Function.Injective R.rootVec := by
  intro u v h
  have e := Sum.inr.inj (Sum.inr.inj h)
  exact congrArg (fun i : ↥R.coords => i.val.1) e

def rootEmb (P : R.V → Prop) : {v // P v} ↪ R.Index :=
  ⟨fun v => R.rootVec v.val,fun _ _ h => Subtype.ext (R.rootVec_inj h)⟩

theorem root_range (P : R.V → Prop) :
    Set.range (R.rootEmb P) = R.hidden (fun v s => s = .root ∧ P v) := by
  ext k
  constructor
  · rintro ⟨⟨v,h⟩,rfl⟩
    exact ⟨rfl,h⟩
  · rcases k with i | (i | ⟨⟨v,s⟩,h⟩)
    · exact False.elim
    · exact False.elim
    · rintro ⟨e,hp⟩
      change s = .root at e
      subst s
      exact ⟨⟨v,hp⟩,rfl⟩

theorem start_set :
    (R.hidden (R.state .load) ∩ R.hidden (R.digit false none)) ∩ R.hidden (R.digit true none) =
      Set.range (R.rootEmb fun v => (R.loc v).start) := by
  rw [root_range]
  ext k
  rcases k with i | (i | ⟨⟨v,s⟩,h⟩)
  · exact ⟨fun h => h.1.1,False.elim⟩
  · exact ⟨fun h => h.1.1,False.elim⟩
  · change ((s = .root ∧ _) ∧ R.digit false none v s) ∧ R.digit true none v s ↔
      s = .root ∧ (R.loc v).start
    cases s <;> simp [digit,Vertex.start,and_assoc]

theorem finish_set :
    R.hidden (R.state .back) ∩ R.hidden (R.digit true none) =
      Set.range (R.rootEmb fun v => (R.loc v).finish) := by
  rw [root_range]
  ext k
  rcases k with i | (i | ⟨⟨v,s⟩,h⟩)
  · exact ⟨fun h => h.1,False.elim⟩
  · exact ⟨fun h => h.1,False.elim⟩
  · change (s = .root ∧ _) ∧ R.digit true none v s ↔ s = .root ∧ (R.loc v).finish
    cases s <;> simp [digit,Vertex.finish]

theorem H_frame : R.H = Frame.H R.Index := by
  have aux (f g : Fintype R.Space) :
      @Law.H R.Space f (@Law.uniform R.Space f _) = @Law.H R.Space g (@Law.uniform R.Space g _) := by
    cases Subsingleton.elim f g
    rfl
  exact aux _ _

theorem double_read (t : Bool → Column → Test (Key M)) (s : Set R.Index)
    (h : ∀ z c, Test.val R.H R.values (t z c) =
      condH R.H (Frame.X z c) (Frame.hide z c s)) :
    stat R.H R.values t false + stat R.H R.values t true = Frame.stat s := by
  rw [Frame.stat,Fintype.sum_bool,add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro c _ <;> rw [h,R.H_frame]

theorem start_read (hn : 0 < n) :
    stat R.H R.values (ztest M) false + stat R.H R.values (ztest M) true =
    Frame.Z n hn R.coords := by
  rw [R.double_read _ (Set.range (R.rootEmb fun v => (R.loc v).start)) _,
    Frame.Z,Frame.stat_emb,Frame.stat_emb,R.start,Fintype.card_fin]
  intro z c
  rw [zval]
  change condH R.H (Frame.X z c)
    (Frame.hide z c (R.hidden (R.state .load)) ⊔ Frame.hide z c (R.hidden (R.digit false none)) ⊔
      Frame.hide z c (R.hidden (R.digit true none))) = _
  rw [Frame.hide_join,Frame.hide_join,R.start_set]

theorem finish_read (hn : 0 < n) :
    stat R.H R.values (ctest M) false + stat R.H R.values (ctest M) true =
    Frame.C n hn R.coords := by
  rw [R.double_read _ (Set.range (R.rootEmb fun v => (R.loc v).finish)) _,
    Frame.C,Frame.stat_emb,Frame.stat_emb,R.finish,Fintype.card_fin]
  intro z c
  rw [cval]
  change condH R.H (Frame.X z c)
    (Frame.hide z c (R.hidden (R.state .back)) ⊔ Frame.hide z c (R.hidden (R.digit true none))) = _
  rw [Frame.hide_join,R.finish_set]

theorem load_read :
    3 * (stat R.H R.values (dtest M) false + stat R.H R.values (dtest M) true) =
    Frame.B n R.coords := by
  have he : Fintype.card {v : R.V // (R.loc v).state = .load} = Fintype.card (Frame.Loading n) := by
    have h := R.count
    have g := Frame.loader_card n
    omega
  rw [R.double_read _ (Set.range (R.rootEmb fun v => (R.loc v).state = .load)) _,
    Frame.B,Frame.stat_emb,Frame.stat_emb,he]
  intro z c
  rw [dval,root_range]
  rfl

end Amplify.Fixed.Impl.Routes
