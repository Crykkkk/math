import Amplify.FixImplRoutes

/-! Simultaneous assignment of the roots in every occurrence of a guard.
A root has a separate copy index even if its label is repeated. -/
noncomputable section
namespace Amplify.Fixed.Impl.Roots
open Classical Finset
variable {Q A : Type} {M : Machine Q A} {a : A} (f : Flow M a)

abbrev Rows (w : ℕ → ℕ) := (t : ℕ) × Fin (w t)
abbrev V := Rows f.L ⊕ Rows f.R ⊕ f.Roots

def loc : V f → Vertex Q A
  | .inl p => ⟨.load, (input M a p.1).stack⟩
  | .inr (.inl p) => ⟨.back, (input M a p.1).stack⟩
  | .inr (.inr p) => ⟨.run p.1.q, p.1.stack⟩

def OK (r : Tag M) :=
  ∃ e : Fin r.k × {v : V f // (loc f v).meets a r} ↪ Fin r.l × V f,
    ∀ p, (loc f p.2.val).reaches (loc f (e p).2) a r (e p).1

theorem pack (r : Tag M) {I : Type} (u : I → Fin r.k × V f) (v : I → Fin r.l × V f)
    (cover : ∀ i x, (loc f x).meets a r → ∃ j, u j = (i,x))
    (inj : Function.Injective v)
    (step : ∀ j, (loc f (u j).2).reaches (loc f (v j).2) a r (v j).1) : OK f r := by
  let X := Fin r.k × {v : V f // (loc f v).meets a r}
  have h (p : X) : ∃ j, u j = (p.1,p.2.val) := cover _ _ p.2.property
  choose g hg using h
  refine ⟨⟨v ∘ g,?_⟩,?_⟩
  · intro p q e
    have z := (hg p).symm.trans ((congrArg u (inj e)).trans (hg q))
    exact Prod.ext (Prod.mk.inj z).1 (Subtype.ext (Prod.mk.inj z).2)
  · intro p
    simpa only [hg] using step (g p)

def splitLoad (i : (t : ℕ) × (Fin (f.L (t+1)) ⊕ Fin (f.W (input M a (t+1))))) :
    Fin 2 × V f :=
  match i with
  | ⟨t,.inl j⟩ => (0,.inl ⟨t+1,j⟩)
  | ⟨t,.inr j⟩ => (1,.inr (.inr ⟨input M a (t+1),j⟩))

theorem splitLoad_inj : Function.Injective (splitLoad f) := by
  rintro ⟨s,i|i⟩ ⟨t,j|j⟩ e
  · have k : s+1 = t+1 := congrArg Sigma.fst (Sum.inl.inj (congrArg Prod.snd e))
    have : s = t := Nat.succ.inj k
    subst t
    have : i = j := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (congrArg Prod.snd e))).2
    rw [this]
  · exact absurd (show (0 : Fin 2) = 1 from congrArg Prod.fst e) (by decide)
  · exact absurd (show (1 : Fin 2) = 0 from congrArg Prod.fst e) (by decide)
  · have eq := Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd e))
    have k := (input_eq (M:=M) (a:=a) (s+1) (t+1)).mp (congrArg Sigma.fst eq)
    have : s = t := Nat.succ.inj k
    subst t
    have : i = j := eq_of_heq (Sigma.mk.inj eq).2
    rw [this]

theorem load_ok (top : Option A) : OK f (.load top) := by
  refine pack f (.load top) (I:=(t : ℕ) × (Fin 4 × Fin (f.L t)))
    (fun z => (z.2.1,.inl ⟨z.1,z.2.2⟩))
    (fun z => splitLoad f ⟨z.1,f.loadMap z.1 z.2⟩) ?_ ?_ ?_
  · rintro i (⟨t,j⟩|(_|_)) h
    · exact ⟨⟨t,i,j⟩,rfl⟩
    · exact absurd h.1 (by simp [loc,Tag.old])
    · exact absurd h.1 (by simp [loc,Tag.old])
  · rintro ⟨s,i⟩ ⟨t,j⟩ e
    have eq := splitLoad_inj f e
    have : s = t := congrArg Sigma.fst eq
    subst t
    have : i = j := (f.loadMap s).injective (eq_of_heq (Sigma.mk.inj eq).2)
    rw [this]
  · rintro ⟨t,i⟩
    dsimp only
    cases f.loadMap t i <;>
      simp [Vertex.reaches,splitLoad,loc,Tag.new,Tag.both,Tag.dir,Tag.write,
        input,Post.cfg,Post.stack,List.replicate_succ]

theorem run_ok (g : Exec M) : OK f (.run g) := by
  refine pack f (.run g) (I := f.Sources g.val)
    (fun z => (z.2.1,.inr (.inr ⟨z.1.val,z.2.2⟩)))
    (fun z => ((0 : Fin 1),.inr (.inr (f.route (act_eq g) z)))) ?_ ?_ ?_
  · rintro i (_|(_|⟨x,j⟩)) h
    · exact absurd h.1 (by simp [loc,Tag.old])
    · exact absurd h.1 (by simp [loc,Tag.old])
    · have e : x.guard = g.val := by
        refine Prod.ext (State.run.inj h.1) ?_
        funext b
        by_cases hb : b = (act g).s
        · subst b; exact h.2.1
        · have : b = (!(act g).s) := by cases b <;> cases q : (act g).s <;> simp_all
          rw [this]; exact h.2.2 rfl
      exact ⟨⟨⟨x,e⟩,i,j⟩,rfl⟩
  · intro i j e
    exact (f.route (act_eq g)).injective (Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd e)))
  · intro z
    simp [Vertex.reaches,loc,Flow.route,Config.move,Tag.new,Tag.both,Tag.dir,Tag.write]

end Amplify.Fixed.Impl.Roots
