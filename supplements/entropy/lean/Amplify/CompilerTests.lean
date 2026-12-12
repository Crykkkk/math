import Amplify.CompilerBase
import Amplify.Good

/-!
Each symbolic site or edge coordinate denotes a singleton label. Joins now
mean union of labels. The compiler enumerates sites, directed bridges and
guards. A guard with no outgoing action contributes no transition tests.
-/
noncomputable section
namespace Amplify.Compiler
open Classical Test

variable {Q A L : Type} [SemilatticeSup L] [OrderBot L]

abbrev Vars (Q A : Type) := Finset (Label Q A)
abbrev Tests (Q A : Type) := List (Test (Label Q A))

def u (z : Bool) : Site Q A (Vars Q A) := fun k => {(z,.inl k)}
def e (z : Bool) : Edge Q A (Vars Q A) := fun k => {(z,.inr k)}

variable {H : L → ℝ} {v : Template Q A L} {ε : ℝ}

theorem eval_u (v : Template Q A L) (z : Bool) (k : SiteKey Q A) :
    (u z k).sup v = site v z k := Finset.sup_singleton

theorem eval_e (v : Template Q A L) (z : Bool) (k : EdgeKey Q A) :
    (e z k).sup v = edge v z k := Finset.sup_singleton

theorem eval_join {ι : Type} [DecidableEq ι] (v : ι → L) (x y : Finset ι) :
    (x ⊔ y).sup v = x.sup v ⊔ y.sup v := Finset.sup_union

def bridges (z i : Bool) : Tests Q A :=
  across (fun j => [fd (e z (.d j i)) (u z (.frame j) ⊔ u (!z) (.frame j))]) ++
  across (fun j => [fd (u (!z) (.aux j i)) (e z (.d j i))])

def roots (z : Bool) (r : Guard Q A) (a : Act Q A) (c : Col) : Tests Q A :=
  let joint := e z (.t r c) ⊔ u z (.w r c)
  let guard := guardPair (u z) r c
  let mask := guard ⊔ e z (.t r c)
  indep joint (src (u z) c ⊔ src (u (!z)) c) ::
  fd joint (frames (u z) ⊔ frames (u (!z))) ::
  fd (src (u z) c) (guard ⊔ u (!z) (.frame c) ⊔ e z (.t r c)) ::
  fd (u (!z) (.state c a.q)) mask ::
  fd (u (!z) (.digit c (!a.s) (some a.b))) mask ::
  fd (u z (.digit c (!a.s) (r.2 (!a.s)))) (guard ⊔ u z (.w r c)) ::
  fd (e (!z) (.d c (!a.s))) joint ::
  ((if r.2 a.s = none then [fd (u (!z) (.digit c a.s none)) mask] else []) ++
   (if r.2 a.s ≠ none then [fd (u (!z) (.p r c a.s)) (mask ⊔ pairD (e z) c a.s)] else []))

def pushes (z : Bool) (r : Guard Q A) (a : Act Q A) (c : Col) : Tests Q A :=
  [fd (e z (.d c (!a.s)))
    (guardPair (u z) r c ⊔ u z (.w r c) ⊔ u (!z) (.p r c (!a.s)) ⊔ pairD (e z) c (!a.s))]

def tails [Fintype A] (z : Bool) (r : Guard Q A) (c : Col) (i : Bool) : Tests Q A :=
  let mask := u z (.p r c i)
  indep mask (src (u z) c) ::
  fd mask (frames (u z)) ::
  (across (fun b => [fd (u z (.digit c i b))
    (mask ⊔ pairL (u z) c i ⊔ pairR (u z) c i b)]) ++
   [fd (e z (.d c i)) (mask ⊔ u (!z) (.p r c i) ⊔ pairL (u z) c i ⊔ pairD (e z) c i)])

theorem bridges_spec (z i : Bool) :
    covered H v ε (bridges z i) ↔ BridgeOK H ε (site v z) (site v (!z)) (edge v z) i := by
  simp only [bridges, covered_append, covered_across, covered_single, value_fd,
    eval_join, eval_u, eval_e]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.d,h.l⟩⟩

theorem roots_spec (z : Bool) (r : Guard Q A) (a : Act Q A) (c : Col) :
    covered H v ε (roots z r a c) ↔
      RootOK H ε (site v z) (site v (!z)) (edge v z) (edge v (!z)) r a c := by
  simp only [roots, covered_cons, covered_append, covered_if, covered_nil, and_true,
    value_mutual, value_fd, src, frames, guardPair, pairAt, pairD, test, eval_join, eval_u, eval_e]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  · intro h
    exact ⟨h.jointMI,h.jointFD,h.decode,h.state,h.newTop,h.oldTop,h.firstD,
      h.emptyPop,h.nonemptyPop⟩

theorem pushes_spec (z : Bool) (r : Guard Q A) (a : Act Q A) (c : Col) :
    covered H v ε (pushes z r a c) ↔
      PushOK H ε (site v z) (site v (!z)) (edge v z) r a c := by
  simp only [pushes, covered_single, value_fd, PushOK, guardPair, pairAt, pairD,
    test, eval_join, eval_u, eval_e]

variable [Fintype Q] [Fintype A]

omit [Fintype Q] in
theorem tails_spec (z : Bool) (r : Guard Q A) (c : Col) (i : Bool) :
    covered H v ε (tails z r c i) ↔
      TailOK H ε (site v z) (site v (!z)) (edge v z) r c i := by
  simp only [tails, covered_cons, covered_append, covered_across, covered_nil, and_true,
    value_mutual, value_fd, src, frames, pairAt, pairL, pairR, pairD, eval_join, eval_u, eval_e]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  · intro h
    exact ⟨h.maskMI,h.maskFD,h.digit,h.d⟩

theorem eval_packet (v : Template Q A L) (z : Bool) :
    (packet (u z)).sup v = packet (site v z) := by
  unfold packet
  generalize (Finset.univ : Finset (SiteKey Q A)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, eval_join, eval_u, ih]

def singles (z : Bool) : Tests Q A :=
  triple (u z (.frame 0)) (u z (.frame 1)) (u z (.frame 2)) ::
  fd (packet (u z)) (frames (u z)) ::
  (across (fun j => across fun q => [fd (u z (.state j q)) (u z (.frame j))]) ++
    (across (fun j => across fun i => across fun b => [fd (u z (.digit j i b)) (u z (.frame j))]) ++
     across (fun j => across fun i => [fd (u z (.aux j i)) (u z (.frame j))])))

theorem singles_spec (z : Bool) :
    covered H v ε (singles z) ↔ SiteOK H ε (site v z) := by
  simp only [singles, covered_cons, covered_append, covered_across, covered_nil, and_true,
    value_triple, value_fd, frames, eval_packet, eval_join, eval_u]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩
  · intro h
    exact ⟨h.tc,h.all,h.state,h.digit,h.aux⟩

def tests (M : Machine Q A) : Tests Q A :=
  indep (packet (u false)) (packet (u true)) ::
  (across (fun z => singles z) ++
    (across (fun z => across fun i => bridges z i) ++
     across (fun z => across fun r => onStep (M.action r) fun a => across fun c =>
       roots z r a c ++ (pushes z r a c ++ across (fun i => tails z r c i)))))

theorem tests_spec (M : Machine Q A) :
    covered H v ε (tests M) ↔ Good M v H ε := by
  simp only [tests, covered_cons, covered_append, covered_across, covered_step,
    value_mutual, eval_packet, singles_spec, bridges_spec, roots_spec, pushes_spec, tails_spec]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,fun z r a c ha => (d z r a ha c).1,
      fun z r a c ha => (d z r a ha c).2.1, fun z r a c i ha => (d z r a ha c).2.2 i⟩
  · intro h
    exact ⟨h.indep,h.single,h.bridge,fun z r a ha c =>
      ⟨h.root z r a c ha,h.push z r a c ha,fun i => h.tail z r a c i ha⟩⟩

def initial (M : Machine Q A) : Tests Q A :=
  let b := fun c => fd (u false (.frame c)) (test (u false) M.start.guard c)
  [b 0, b 1, b 2]

omit [Fintype Q] [Fintype A] in
theorem initial_spec (M : Machine Q A) (v : Template Q A L) (H : L → ℝ) :
    total H v (initial M) = seed M v H := by
  simp only [initial, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    seed, Fin.sum_univ_three, value_fd, test, eval_join, eval_u, add_assoc]

end Amplify.Compiler
