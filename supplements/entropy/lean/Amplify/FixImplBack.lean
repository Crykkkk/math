import Amplify.FixImplPort

noncomputable section
namespace Amplify.Fixed.Impl.Roots
open Classical Finset
variable {Q A : Type} {M : Machine Q A} {a : A} (f : Flow M a)

def wrap (i : (t : ℕ) × Fin 16 × Fin (f.R t)) : Fin 16 × V f :=
  (i.2.1,.inr (.inl ⟨i.1,i.2.2⟩))

theorem wrap_inj : Function.Injective (wrap f) := by
  rintro ⟨s,i,j⟩ ⟨t,p,q⟩ h
  have e := Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd h))
  have : s = t := congrArg Sigma.fst e
  subst t
  have h₁ : i = p := congrArg Prod.fst h
  have h₂ : j = q := eq_of_heq (Sigma.mk.inj e).2
  rw [h₁,h₂]

theorem return_inj {w : ℕ → ℕ} (d : ∀ t, Fin (w t) ↪ Fin 16 × Fin (f.R t)) :
    Function.Injective (fun z : Rows w => wrap f ⟨z.1,d z.1 z.2⟩) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ e
  have k := wrap_inj f e
  have : s = t := congrArg Sigma.fst k
  subst t
  have : i = j := (d s).injective (eq_of_heq (Sigma.mk.inj k).2)
  rw [this]

theorem back_ok : OK f (.back false) := by
  refine pack f (.back false) (I:=Rows (fun t => f.R (t+1)))
    (fun p => ((0 : Fin 1),.inr (.inl ⟨p.1+1,p.2⟩)))
    (fun p => wrap f ⟨p.1,f.backMap p.1 p.2⟩) ?_
    (return_inj f (w:=fun t => f.R (t+1)) f.backMap) ?_
  · rintro i (_|(⟨t,j⟩|_)) h
    · exact absurd h.1 (by simp [loc,Tag.old])
    · cases t with
      | zero => exact absurd h.2.1 (by simp [Tag.dir,Tag.popTop,loc,input,Post.cfg,Post.stack])
      | succ t =>
        refine ⟨⟨t,j⟩,?_⟩
        exact Prod.ext (Subsingleton.elim (α:=Fin 1) _ _) rfl
    · exact absurd h.1 (by simp [loc,Tag.old])
  · intro z
    simp [wrap,loc,Vertex.reaches,Tag.new,Tag.dir,Tag.both,input,Post.cfg,Post.stack,
      List.replicate_succ]

theorem entry_ok : OK f (.back true) := by
  refine pack f (.back true) (I:=Rows (fun t => f.W (input M a (t+1))))
    (fun p => ((0 : Fin 1),.inr (.inr ⟨input M a (p.1+1),p.2⟩)))
    (fun p => wrap f ⟨p.1,f.entryMap p.1 p.2⟩) ?_
    (return_inj f (w:=fun t => f.W (input M a (t+1))) f.entryMap) ?_
  · rintro i (_|(_|⟨x,j⟩)) h
    · exact absurd h.1 (by simp [loc,Tag.old])
    · exact absurd h.1 (by simp [loc,Tag.old])
    · have q : x.q = M.init := State.run.inj h.1
      obtain ⟨t,rfl⟩ := f.fresh x q (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt))
      cases t with
      | zero => exact absurd h.2.1 (by simp [Tag.dir,Tag.popTop,loc,input,Post.cfg,Post.stack])
      | succ t =>
        refine ⟨⟨t,j⟩,?_⟩
        exact Prod.ext (Subsingleton.elim (α:=Fin 1) _ _) rfl
  · intro z
    simp [wrap,loc,Vertex.reaches,Tag.new,Tag.dir,Tag.both,input,Post.cfg,Post.stack,
      List.replicate_succ]

theorem ok (r : Tag M) : OK f r := by
  match r with
  | .load b => exact load_ok f b
  | .back true => exact entry_ok f
  | .back false => exact back_ok f
  | .run g => exact run_ok f g

end Amplify.Fixed.Impl.Roots
