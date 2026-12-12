import Amplify.CompilerRaw

/-! Primitive-recursive generation of the local machine tests. The two
directions, three columns and finite tape alphabet are fixed while the
input and its finite state list vary. -/
namespace Amplify.Raw
open Primrec

namespace Proof

variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem cons {a : X → Y} {l : X → List Y} (ha : Primrec a) (hl : Primrec l) :
    Primrec fun x => a x :: l x := list_cons.comp ha hl

theorem single {a : X → Y} (ha : Primrec a) :
    Primrec fun x => [a x] := cons ha (const [])

theorem app {l r : X → List Y} (hl : Primrec l) (hr : Primrec r) :
    Primrec fun x => l x ++ r x := list_append.comp hl hr

theorem mapFixed {l : X → List Y} {g : Y → Z} (hl : Primrec l) (hg : Primrec g) :
    Primrec fun x => (l x).map g :=
  Primrec.list_map hl (Primrec₂.mk (hg.comp snd))

theorem flatFixed {l : X → List Y} {g : Y → List Z} (hl : Primrec l) (hg : Primrec g) :
    Primrec fun x => (l x).flatMap g :=
  Primrec.list_flatMap hl (Primrec₂.mk (hg.comp snd))

omit [Primcodable Y] in
theorem mapConst (l : List Y) {g : X → Y → Z} (hg : ∀ y, Primrec fun x => g x y) :
    Primrec fun x => l.map (g x) := by
  induction l with
  | nil => exact const []
  | cons y l ih => exact cons (hg y) ih

omit [Primcodable Y] in
theorem flatConst (l : List Y) {g : X → Y → List Z} (hg : ∀ y, Primrec fun x => g x y) :
    Primrec fun x => l.flatMap (g x) := by
  induction l with
  | nil => exact const []
  | cons y l ih => exact app (hg y) ih

theorem dep {f g : X → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => fd (f x) (g x) :=
  (const false).pair ((const false).pair (hf.pair (hg.pair (const []))))

theorem indep {f g : X → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => mutualInfo (f x) (g x) :=
  (const false).pair ((const true).pair (hf.pair (hg.pair (const []))))

theorem keyP (z : Bool) (j : Col) (t : ℕ) {i : X → Bool} {r : X → RGuard}
    (hi : Primrec i) (hr : Primrec r) :
    Primrec fun x => key z j t (i x) (r x) :=
  Primrec.encode.comp ((const z).pair ((const j).pair ((const t).pair (hi.pair hr))))

theorem stateP (z : Bool) (j : Col) {q : X → ℕ} (hq : Primrec q) :
    Primrec fun x => state z j (q x) :=
  keyP z j 1 (const false) (hq.pair (const (none,none)))

theorem digitP (z : Bool) (j : Col) {i : X → Bool} {a : X → Option ℕ}
    (hi : Primrec i) (ha : Primrec a) :
    Primrec fun x => digit z j (i x) (a x) :=
  keyP z j 2 hi ((const 0).pair (ha.pair (const none)))

theorem wP (z : Bool) (j : Col) {r : X → RGuard} (hr : Primrec r) :
    Primrec fun x => w z (r x) j := keyP z j 4 (const false) hr

theorem maskP (z : Bool) (j : Col) {r : X → RGuard} {i : X → Bool}
    (hr : Primrec r) (hi : Primrec i) :
    Primrec fun x => mask z (r x) j (i x) := keyP z j 5 hi hr

theorem bridgeP (z : Bool) (j : Col) {i : X → Bool} (hi : Primrec i) :
    Primrec fun x => bridge z j (i x) := keyP z j 6 hi (const (0,none,none))

theorem centralP (z : Bool) (j : Col) {r : X → RGuard} (hr : Primrec r) :
    Primrec fun x => central z (r x) j := keyP z j 7 (const false) hr

theorem getP {r : X → RGuard} {i : X → Bool} (hr : Primrec r) (hi : Primrec i) :
    Primrec fun x => get (r x) (i x) :=
  Primrec.ite (Primrec.eq.comp hi (const true)) (snd.comp (snd.comp hr)) (fst.comp (snd.comp hr))

theorem checksP (z : Bool) (c : Col) {r : X → RGuard} (hr : Primrec r) :
    Primrec fun x => checks z (r x) c :=
  cons (stateP z c (fst.comp hr))
    (cons (digitP z c (const false) (fst.comp (snd.comp hr)))
      (single (digitP z c (const true) (snd.comp (snd.comp hr)))))

theorem bothP (z : Bool) (c : Col) {r : X → RGuard} (hr : Primrec r) :
    Primrec fun x => both z (r x) c :=
  app (checksP z (first c) hr) (checksP z (second c) hr)

theorem bothDP (z : Bool) (c : Col) {i : X → Bool} (hi : Primrec i) :
    Primrec fun x => bothD z c (i x) :=
  cons (bridgeP z (first c) hi) (single (bridgeP z (second c) hi))

theorem guardsP (ts : Tops) : Primrec fun qs => guards qs ts := by
  unfold guards
  apply flatFixed Primrec.id
  apply flatConst ts
  intro l
  apply mapConst ts
  intro r
  exact Primrec.id.pair (const (l,r))

theorem coordsP (z : Bool) (ts : Tops) :
    Primrec fun qs => coords z qs ts (guards qs ts) := by
  unfold coords
  apply flatConst cols
  intro j
  apply cons (const (frame z j))
  apply app (mapFixed Primrec.id (stateP z j Primrec.id))
  apply app (const _)
  apply flatFixed (guardsP ts)
  exact cons (wP z j Primrec.id) (cons (maskP z j Primrec.id (const false))
    (single (maskP z j Primrec.id (const true))))

theorem singlesP (z : Bool) (ts : Tops) :
    Primrec fun qs => singles z qs ts (guards qs ts) := by
  unfold singles
  apply cons (const _)
  apply cons (dep (coordsP z ts) (const (allFrames z)))
  refine app ?_ (const _)
  apply flatConst cols
  intro j
  exact mapFixed Primrec.id (dep (single (stateP z j Primrec.id)) (const [frame z j]))

theorem rootsP (z : Bool) (c : Col) :
    Primrec fun cmd : RGuard × RAct => roots z cmd.1 cmd.2 c := by
  have hs : Primrec fun cmd : RGuard × RAct => cmd.2.2.1 := fst.comp (snd.comp snd)
  have hp := Primrec.not.comp hs
  have hg := bothP (X := RGuard × RAct) z c fst
  have ht := app hg (single (centralP z c fst))
  have hj := app (single (centralP (X := RGuard × RAct) z c fst)) (single (wP z c fst))
  have hb : Primrec fun cmd : RGuard × RAct => some cmd.2.2.2 :=
    option_some.comp (snd.comp (snd.comp snd))
  have he := Primrec.eq.comp (getP fst hs) (const none)
  unfold roots
  apply cons (indep hj (const _))
  apply cons (dep hj (const _))
  apply cons (dep (const _) (app (app hg (const _)) (single (centralP z c fst))))
  apply cons (dep (single (stateP (!z) c (fst.comp snd))) ht)
  apply cons (dep (single (digitP (!z) c hp hb)) ht)
  apply cons (dep (single (digitP z c hp (getP fst hp))) (app hg (single (wP z c fst))))
  apply cons (dep (single (bridgeP (!z) c hp)) hj)
  exact app (Primrec.ite he (single (dep (single (digitP (!z) c hs (const none))) ht))
    (const [])) (Primrec.ite he.not
      (single (dep (single (maskP (!z) c fst hs)) (app ht (bothDP z c hs)))) (const []))

theorem pushesP (z : Bool) (c : Col) :
    Primrec fun cmd : RGuard × RAct => pushes z cmd.1 cmd.2 c := by
  have hi : Primrec fun cmd : RGuard × RAct => !cmd.2.2.1 :=
    Primrec.not.comp (fst.comp (snd.comp snd))
  exact single (dep (single (bridgeP z c hi))
    (app (app (app (bothP z c fst) (single (wP z c fst)))
      (single (maskP (!z) c fst hi))) (bothDP z c hi)))

theorem tailsP (z : Bool) (c : Col) (i : Bool) (ts : Tops) :
    Primrec fun cmd : RGuard × RAct => tails z cmd.1 c i ts := by
  have hm := single (maskP (X := RGuard × RAct) z c fst (const i))
  unfold tails
  apply cons (indep hm (const _))
  apply cons (dep hm (const _))
  refine app ?_ (single (dep (const _) (app (app (app hm
    (single (maskP (!z) c fst (const i)))) (const _)) (const _))))
  apply mapConst ts
  intro b
  exact dep (const _) (app (app hm (const _)) (const _))

theorem rowsP (z : Bool) (ts : Tops) :
    Primrec fun cmd : RGuard × RAct => cols.flatMap (fun c =>
      roots z cmd.1 cmd.2 c ++ (pushes z cmd.1 cmd.2 c ++
        flags.flatMap (fun i => tails z cmd.1 c i ts))) := by
  apply flatConst cols
  intro c
  exact app (rootsP z c) (app (pushesP z c) (flatConst flags (fun i => tailsP z c i ts)))

end Proof

open Proof

theorem initial_prim : Primrec initial := by
  have h (c : Col) : Primrec fun q : ℕ => fd [frame false c] (checks false (q,none,none) c) :=
    dep (const _) (checksP false c (Primrec.id.pair (const (none,none))))
  exact cons (h 0) (cons (h 1) (single (h 2)))

variable {α : Type} [Primcodable α] {Q : α → Type} {A : Type} {M : ∀ x, Machine (Q x) A}
  (p : MachinePresentation M)

theorem commands_prim : Primrec (commands p) := by
  unfold commands
  apply Primrec.list_flatMap ((guardsP _).comp p.qs_prim)
  apply Primrec₂.mk
  apply Primrec.list_map (optionToList.comp p.step_prim)
  exact Primrec₂.mk ((snd.comp fst).pair snd)

theorem tests_prim : Primrec (tests p) := by
  unfold tests rowSet
  apply cons (indep ((coordsP false _).comp p.qs_prim) ((coordsP true _).comp p.qs_prim))
  refine app ?_ (app (const _) ?_)
  · apply flatConst flags
    intro z
    exact (singlesP z _).comp p.qs_prim
  · apply flatConst flags
    intro z
    exact flatFixed (commands_prim p) (rowsP z _)

end Amplify.Raw
