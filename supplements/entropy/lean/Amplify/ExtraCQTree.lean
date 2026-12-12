import Amplify.ExtraCQCone

/-! Inductive join trees. The join operation adds a single edge between two
disjoint trees of atom occurrences. It requires both endpoints to contain
every variable appearing on both sides of the new edge, exactly the
running-intersection condition. The list permutation arranges occurrence
order without losing repetitions. Empty words are admitted as a base case. -/
namespace Amplify.CQ.Code

inductive JoinTree : Word → Prop where
  | empty : JoinTree []
  | single (a : AtomWord) : JoinTree [a]
  | join {u v w : Word} {a b : AtomWord}
      (lu : JoinTree u) (rv : JoinTree v) (la : a ∈ u) (rb : b ∈ v)
      (edge : ∀ i ∈ vars u, i ∈ vars v → i ∈ a.2 ∧ i ∈ b.2)
      (perm : (u ++ v).Perm w) : JoinTree w

variable {q p : Word}

theorem JoinTree.attach {b : AtomWord} (h : JoinTree q) (hb : b ∈ q) (a : AtomWord)
    (he : ∀ i ∈ a.2, i ∈ vars q → i ∈ b.2) {w : Word} (hp : (a::q).Perm w) :
    JoinTree w := by
  refine .join (.single a) h List.mem_cons_self hb ?_ hp
  intro i hi hq
  have ha : i ∈ a.2 := by simpa [vars] using hi
  exact ⟨ha,he i ha hq⟩

theorem JoinTree.disjoint (hp : JoinTree p) (hq : JoinTree q)
    (hd : ∀ i ∈ vars p, i ∉ vars q) : JoinTree (p ++ q) := by
  by_cases hl : p = []
  · simpa [hl] using hq
  by_cases hr : q = []
  · simpa [hr] using hp
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hl
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hr
  exact .join hp hq ha hb (fun i hi hj => False.elim (hd i hi hj)) (.refl _)

theorem JoinTree.map (h : JoinTree q) (f : AtomWord → AtomWord)
    (hf : ∀ (u v : Word) (a b : AtomWord),
      (∀ i ∈ vars u, i ∈ vars v → i ∈ a.2 ∧ i ∈ b.2) →
      ∀ i ∈ vars (u.map f), i ∈ vars (v.map f) → i ∈ (f a).2 ∧ i ∈ (f b).2) :
    JoinTree (q.map f) := by
  induction h with
  | empty => exact .empty
  | single a => exact .single _
  | @join u v w a b _ _ ha hb e hp ih1 ih2 =>
    refine .join ih1 ih2 (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) (hf u v a b e) ?_
    rw [← List.map_append]
    exact hp.map _

theorem mem_rename {f : ℕ → ℕ} {i : ℕ} :
    i ∈ vars (rename f q) ↔ ∃ j ∈ vars q, f j = i := by
  simp only [vars,List.mem_toFinset,List.mem_flatMap,rename]
  constructor
  · rintro ⟨a,ha,hi⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hi
    exact ⟨j,⟨b,hb,hj⟩,he⟩
  · rintro ⟨j,⟨b,hb,hj⟩,rfl⟩
    exact ⟨_,List.mem_map_of_mem hb,List.mem_map_of_mem hj⟩

theorem JoinTree.renamed (h : JoinTree q) {f : ℕ → ℕ} (hf : Function.Injective f) :
    JoinTree (rename f q) := by
  refine h.map (fun a => (a.1,a.2.map f)) ?_
  intro u v a b e i hu hv
  obtain ⟨j,hj,rfl⟩ := (mem_rename (f := f) (q := u)).mp hu
  obtain ⟨k,hk,he⟩ := (mem_rename (f := f) (q := v)).mp hv
  have ke := hf he
  subst k
  exact ⟨List.mem_map_of_mem (e j hj hk).1,List.mem_map_of_mem (e j hj hk).2⟩

theorem JoinTree.coned (h : JoinTree q) : JoinTree (cone q) := by
  refine h.map pin ?_
  intro u v a b e i hu hv
  cases i with
  | zero => exact ⟨List.mem_cons_self,List.mem_cons_self⟩
  | succ i =>
    obtain ⟨ha,hb⟩ := e i ((mem_cone_succ (q := u) i).mp hu)
      ((mem_cone_succ (q := v) i).mp hv)
    exact ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem ha),
      List.mem_cons_of_mem _ (List.mem_map_of_mem hb)⟩

theorem JoinTree.product (hp : JoinTree p) (hq : JoinTree q) : JoinTree (times p q) := by
  have he : Function.Injective evenName := by intro x y h; unfold evenName at h; omega
  have ho : Function.Injective oddName := by intro x y h; unfold oddName at h; omega
  refine (hp.renamed he).disjoint (hq.renamed ho) ?_
  intro i h1 h2
  obtain ⟨x,_,rfl⟩ := mem_rename.mp h1
  obtain ⟨y,_,hy⟩ := mem_rename.mp h2
  unfold evenName oddName at hy
  omega

theorem JoinTree.power (h : JoinTree q) (k : ℕ) : JoinTree (copies q k) := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact h.product ih

theorem JoinTree.repeated (a : AtomWord) (k : ℕ) : JoinTree (List.replicate (k+1) a) := by
  induction k with
  | zero => exact .single a
  | succ k ih =>
    rw [List.replicate_succ]
    exact ih.attach (b := a) (by simp) a (fun _ h _ => h) (.refl _)

theorem join_block (xs : List ℕ) (P : List (List ℕ)) : JoinTree (block xs P) := by
  induction P with
  | nil => exact .single _
  | cons s P ih =>
    apply ih.attach (b := (0,xs)) List.mem_cons_self (aux xs s)
    · intro i hi _
      exact (List.mem_filter.mp hi).1
    · exact List.Perm.swap _ _ _

theorem join_leaves (xs : List ℕ) (k : ℕ) (P : List (List ℕ)) :
    JoinTree (leaves xs k P) := by
  induction P with
  | nil => exact .empty
  | cons s P ih => exact (JoinTree.repeated _ _).product ih

def center (xs : List ℕ) (k : ℕ) : AtomWord := (0,xs.map (fun i => rootName i k))

theorem join_star_aux (xs : List ℕ) (N : List (List ℕ)) :
    JoinTree (star xs N) ∧ center xs N.length ∈ star xs N := by
  induction N with
  | nil =>
    refine ⟨.single _,?_⟩
    simp [center,star,rootName]
  | cons s N ih =>
    have he : Function.Injective evenName := by intro x y h; unfold evenName at h; omega
    have hc : center xs (s::N).length ∈ rename evenName (star xs N) := by
      apply List.mem_map.mpr
      exact ⟨_,ih.2,by simp [center,Function.comp_def,rootName]⟩
    refine ⟨?_,List.mem_cons_of_mem _ hc⟩
    refine (ih.1.renamed he).attach hc (newRow xs s N.length) ?_ (.refl _)
    intro i hi hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨k,_,hk⟩ := mem_rename.mp hu
    by_cases hs : j ∈ s
    · rw [if_pos hs]
      exact List.mem_map.mpr ⟨j,hj,rfl⟩
    · rw [if_neg hs] at hk
      unfold oddName evenName at hk
      omega

theorem compile_trees (F : EncodedInequality) :
    JoinTree (compile F).1 ∧ JoinTree (compile F).2 :=
  ⟨(join_block _ _).power _,(join_star_aux _ _).1.product (join_leaves _ _ _)⟩

theorem compile_nonempty (F : EncodedInequality) :
    (compile F).1 ≠ [] ∧ (compile F).2 ≠ [] := by
  have hs : star F.1 F.2.2 ≠ [] := List.ne_nil_of_mem (join_star_aux F.1 F.2.2).2
  simp [compile,copies,times,rename,block,hs]

end Amplify.CQ.Code
