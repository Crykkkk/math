import Amplify.FixImplAt

/-! The actual loading, execution and read-back paths on the same chain.
A starting point s is either site 0 or site 1. -/
noncomputable section
namespace Amplify.Fixed.Impl
open Classical Finset Rect
variable {Q A L : Type} {M : Machine Q A} {a : A}

variable {n N t : ℕ} {s : ℤ}

def marked (a : A) (q : State Q) (t : ℕ) : Cfg Q A :=
  Post.cfg q [] (List.replicate t a)

def raiseCfg (x : Config Q A) : Cfg Q A := ⟨.run x.q,x.stack⟩
def place (M : Machine Q A) (a : A) (n : ℕ) (s : ℤ) : ℕ → ℤ
  | 0 => s - n
  | t+1 => place M a n s t +
    match M.action (path M a n t).guard with
    | none => 0
    | some b => offset b.s

theorem marked_located (hs : 0 ≤ s ∧ s ≤ 1) (q : State Q) (t : ℕ) :
    Located (t+1) (s-t) (marked a q t) := by
  simp [Located,marked,Post.cfg,Post.stack]
  omega

theorem run_located (hs : 0 ≤ s ∧ s ≤ 1) (t : ℕ) :
    Located (n+1+t) (place M a n s t) (raiseCfg (path M a n t)) := by
  induction t with
  | zero => exact marked_located hs (.run M.init) n (a:=a)
  | succ t ih =>
    cases e : M.action (path M a n t).guard with
    | none =>
      simp only [path,nextCfg,e,place,add_zero]
      unfold Located at *
      omega
    | some b =>
      rw [path_step M a e,place,e]
      exact ih.move ⟨.run b.q,b.s,b.b⟩

variable [Fintype Q] [Fintype A] {Ω : Type} [Fintype Ω] {μ : Law Ω}
    {v : Values M (Obs Ω)} {δ : ℝ}

abbrev Horizon (μ : Law Ω) (v : Values M (Obs Ω)) (n N : ℕ) :=
  Chain μ (packets v) (-((n:ℤ)+N+3)) ((n:ℤ)+N+3)

variable (C : Horizon μ v n N) (ok : Laws (bound μ.H δ) a v)
    (hs : 0 ≤ s ∧ s ≤ 1)

def loadV (a : A) (s : ℤ) (t : ℕ) :=
  (board C).total C.law.H true (s-t) (marked a .load t)
def entryV (a : A) (s : ℤ) (t : ℕ) :=
  (board C).total C.law.H true (s-t) (marked a (.run M.init) t)
def backV (a : A) (s : ℤ) (t : ℕ) :=
  (board C).total C.law.H false (s-t) (marked a .back t)
def execV (a : A) (s : ℤ) (t : ℕ) :=
  (board C).total C.law.H true (place M a n s t) (raiseCfg (path M a n t))

include ok hs

theorem loading (t : ℕ) (ht : t < n) : OnTape C δ 4 2 (loadV C a s t)
    (two (loadV C a s (t+1)) (entryV C a s (t+1))) (LoadShape t) := by
  let r : Tag M := .load (List.replicate t a).head?
  let x := marked a (.load : State Q) t
  have ha : applies a r x := ⟨rfl,rfl,fun _ => rfl⟩
  have hp := marked_located (a:=a) hs (.load : State Q) t
  refine on_tape C ok (t:=t+1) (by omega) (by omega) hp ha (shape:=LoadShape t) ?_ le_rfl ?_
  · refine ⟨rfl,rfl,rfl,?_⟩
    exact List.length_replicate
  · intro j
    have eq : successor a r x j = marked a (r.new j) (t+1) := by
      apply congrArg (Config.mk (r.new j))
      funext i
      cases i
      · rfl
      · exact List.replicate_succ.symm
    have ez : s - (t:ℤ) + offset r.dir = s - ↑(t+1) := by
      change s - (t:ℤ) + (-1) = _
      omega
    rw [ez,eq]
    unfold two loadV entryV
    change (board C).total C.law.H true _ (marked a
      (if j = (0:Fin 2) then .load else .run M.init) _) ≤ _
    split <;> exact le_rfl

theorem readback (e : Bool) (t : ℕ) (ht : t+1 < n) : OnTape C δ 1 16
    (if e then entryV C a s (t+1) else backV C a s (t+1))
    (fun _ => backV C a s t) (PopShape t) := by
  let r : Tag M := .back e
  let x := marked a r.old (t+1)
  have ha : applies a r x := by
    refine ⟨rfl,?_,by simp [r,Tag.both]⟩
    simp [x,r,marked,Post.cfg,Post.stack,Tag.dir,Tag.popTop,List.replicate_succ]
  have hp := marked_located (a:=a) hs r.old (t+1)
  refine on_tape C ok (t:=t+1+1) (by omega) (by omega) hp ha (shape:=PopShape t) ?_ ?_ ?_
  · exact ⟨rfl,rfl,List.length_replicate⟩
  · cases e with
    | false => exact le_rfl
    | true =>
      rw [if_pos rfl]
      unfold entryV Board.total
      apply sum_le_sum
      intro i _
      exact C.law.shannon.cdecr (sup_le_sup le_sup_left le_rfl) _
  · intro j
    have ez : s - (↑(t+1):ℤ) + offset r.dir = s - (t:ℤ) := by
      change _ + (1:ℤ) = _
      omega
    have ep : (successor a r x j).stack true = List.replicate t a := by
      change (List.replicate (t+1) a).tail = _
      rw [List.replicate_succ]; rfl
    rw [ez]
    unfold backV
    apply sum_le_sum
    intro c _
    change condH _ _ ((board C).u _ (.state c .back) ⊔ (board C).stackEv _ _ _ true) ≤ _
    unfold Board.stackEv
    rw [ep]
    exact le_rfl

theorem executing (live : Live M a n N) (t : ℕ) (ht : t < N) :
    OnTape C δ 2 1 (execV C a s t) (fun _ => execV C a s (t+1)) (ExecShape M a n t) := by
  let g : Exec M := ⟨(path M a n t).guard,live t ht⟩
  let r : Tag M := .run g
  have e : M.action (path M a n t).guard = some (act g) := act_eq g
  have ha : applies a r (raiseCfg (path M a n t)) := ⟨rfl,rfl,fun _ => rfl⟩
  have hp := run_located (M:=M) (a:=a) (n:=n) hs t
  refine on_tape C ok (t:=n+1+t) (by omega) (by omega) hp ha
    (shape:=ExecShape M a n t) ?_ le_rfl ?_
  · exact ⟨act g,e,rfl,rfl,rfl,rfl⟩
  · intro j
    unfold execV
    rw [path_step M a e,place,e]
    exact le_rfl

end Amplify.Fixed.Impl
