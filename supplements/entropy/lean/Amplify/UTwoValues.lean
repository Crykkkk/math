import Amplify.UCUniversal
import Amplify.ULemma3

/-! Two exact values for a minimum over three fixed integer statistics.
We use zero-based indices. The coefficient at index n is 4^(n+1).
The language allows trailing zeroes, which leave both bitsums unchanged. -/
noncomputable section
namespace Amplify.U.TwoValues
open Classical Select Select.Cert Tree
set_option synthInstance.maxSize 2048

abbrev W := List (Letter (Fin 0))
abbrev V := Input (Fin 0)
abbrev I := Option (Option (Option (Fin 0)))
def tag (n : ℕ) := 2*n+1
def u (n : ℕ) : ℝ := 4^(n+1)
def t (n : ℕ) : ℝ := (mark (tag n) : ℝ)
def c (P : ℕ → Prop) (n : ℕ) : ℝ := if P n then 2 else 17/4
def D (P : ℕ → Prop) (w : W) := ∃ m, Valid w (tag m) (fun i => Fin.elim0 i) ∧ P m

theorem language {P : ℕ → Prop} (re : REPred P) : REPred (D P) := by
  obtain ⟨i,hi⟩ := indexAux P re
  let test := fun z : W × ℕ × ℕ =>
    Valid z.1 (tag z.2.1) (fun i => Fin.elim0 i) ∧
    Nat.Partrec.Code.evaln z.2.2 (program i) (serial z.2.1) ≠ none
  have hm : Primrec (fun z : W × ℕ × ℕ => z.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun z : W × ℕ × ℕ => tag z.2.1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
  have pr : PrimrecPred test :=
    (valid_pr Primrec.fst ht (Primrec.const (fun j : Fin 0 => Fin.elim0 j))).and
      (PrimrecPred.not (Primrec.eq.comp
        (Nat.Partrec.Code.primrec_evaln.comp
          (((Primrec.snd.comp Primrec.snd).pair (Primrec.const (program i))).pair
            (Primrec.encode.comp hm))) (Primrec.const none)))
  refine (exists_re pr).of_eq ?_
  intro w
  constructor
  · rintro ⟨⟨m,k⟩,hv,hn⟩
    refine ⟨m,hv,(hi m).mp ?_⟩
    cases e : Nat.Partrec.Code.evaln k (program i) (serial m) with
    | none => exact False.elim (hn e)
    | some y => exact Part.dom_iff_mem.mpr ⟨y,Nat.Partrec.Code.evaln_sound e⟩
  · rintro ⟨m,hv,hp⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ((hi m).mpr hp)
    obtain ⟨k,hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    refine ⟨(m,k),hv,?_⟩
    change Nat.Partrec.Code.evaln k (program i) (serial m) ≠ none
    rw [Option.mem_def.mp hk]
    simp

theorem u_ge (n : ℕ) : 4 ≤ u n := by
  simpa [u] using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num)
    (show 1 ≤ n+1 by omega)

theorem ut (n : ℕ) : u n * t n = 1 := by
  unfold u t mark tag
  push_cast
  rw [show 2*n+1+1 = 2*(n+1) by omega,pow_mul,← mul_pow]
  norm_num

theorem t_step (n : ℕ) : t (n+1) = t n / 4 := by
  unfold t
  rw [show tag (n+1) = tag n + 1 + 1 by unfold tag; omega,mark_succ,mark_succ]
  ring

theorem separated {m n : ℕ} (h : m ≠ n) :
    (u n*t m-4) * (u n*t m-1/4) ≥ 0 := by
  have pos : 0 ≤ u n := by linarith [u_ge n]
  rcases lt_or_gt_of_ne h with e | e
  · have a : t n ≤ t (m+1) := mark_antitone (by unfold tag; omega)
    rw [t_step] at a
    have b := mul_le_mul_of_nonneg_left a pos
    rw [ut] at b
    exact mul_nonneg (by linarith) (by linarith)
  · have a : t m ≤ t (n+1) := mark_antitone (by unfold tag; omega)
    rw [t_step] at a
    have b := mul_le_mul_of_nonneg_left a pos
    rw [← mul_div_assoc, ut] at b
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

def L (P : ℕ → Prop) (n : ℕ) (v : V) :=
  v none - c P n * u n * v (some none) + u n ^ 2 * v (some (some none))

theorem onHull {P : ℕ → Prop} (n : ℕ) {v : V}
    (h : Hull (generators (fun b => b) (D P)) v) : 0 ≤ L P n v := by
  induction h with
  | zero => simp [L]
  | basic hx =>
    obtain ⟨w,⟨m,hv,hm⟩,rfl⟩ := hx
    obtain ⟨a,b⟩ := valid_marks hv
    change 0 ≤ L P n (word w)
    unfold L
    rw [a,b,show word w none = 1 from rfl]
    change 0 ≤ 1 - c P n * u n * t m + u n ^ 2 * t m ^ 2
    by_cases p : P n
    · rw [c,if_pos p]
      linarith only [sq_nonneg (u n*t m - 1)]
    · rw [c,if_neg p]
      linarith only [separated (m:=m) (n:=n) (by rintro rfl; contradiction)]
  | @add x y _ _ hx hy =>
    rw [show L P n (x+y) = L P n x + L P n y by simp only [L, Pi.add_apply]; ring]
    exact add_nonneg hx hy
  | @scale a x ha _ hx =>
    rw [show L P n (a • x) = a * L P n x by simp only [L,Pi.smul_apply,smul_eq_mul]; ring]
    exact mul_nonneg ha hx

theorem exact_word {P : ℕ → Prop} (next : ∀ n, ¬ P n → P (n+1)) (n : ℕ) :
    ∃ w, D P w ∧ 0 < word w (some none) ∧ L P n (word w) = 0 := by
  have key : ∃ m, P m ∧ 1 - c P n * (u n*t m) + (u n*t m)^2 = 0 := by
    by_cases p : P n
    · exact ⟨n,p,by rw [ut,c,if_pos p]; norm_num⟩
    · refine ⟨n+1,next n p,?_⟩
      rw [t_step,← mul_div_assoc,ut,c,if_neg p]
      norm_num
  obtain ⟨m,hm,eq⟩ := key
  obtain ⟨w,hw⟩ := valid_exists (tag m) (fun j : Fin 0 => Fin.elim0 j)
  obtain ⟨a,b⟩ := valid_marks hw
  refine ⟨w,⟨m,hw,hm⟩,a.symm ▸ mark_pos _,?_⟩
  rw [L,a,b,show word w none = 1 from rfl]
  unfold t at eq
  linarith only [eq]

theorem robust {P : ℕ → Prop} (n : ℕ) {v : V} {a : ℕ} {δ : ℝ} (nn : 0 ≤ δ)
    (h : Near (fun b => b) (D P) a δ v) :
    0 ≤ L P n v + 3 * u n ^ 2 * (Tree.factor a * δ) := by
  have hu := u_ge n
  have hu' : 0 < u n := by linarith
  have hc : 0 ≤ c P n ∧ c P n ≤ 17/4 := by unfold c; split <;> norm_num
  have b : 1 + c P n*u n + u n ^ 2 ≤ 3*u n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) hu'.le]
  apply le_of_forall_pos_le_add
  intro ε ep
  let e := ε / (3*u n ^ 2)
  have pe : 0 < e := by unfold e; positivity
  obtain ⟨y,hy,dist⟩ := h e pe
  have fe : 3 * u n ^ 2 * e = ε := by unfold e; field_simp
  have eb := mul_le_mul_of_nonneg_right b
    (show 0 ≤ (Tree.factor a:ℝ)*δ + e by positivity)
  have d₀ := (abs_le.mp (dist none)).1
  have d₁ := mul_le_mul_of_nonneg_left (abs_le.mp (dist (some none))).2
    (mul_nonneg hc.1 hu'.le)
  have d₂ := mul_le_mul_of_nonneg_left (abs_le.mp (dist (some (some none)))).1 (sq_nonneg (u n))
  have ly := onHull n hy
  unfold L at ly ⊢
  linarith only [ly, fe, eb, d₀, d₁, d₂]

variable {K : Type} [Fintype K]
def A (a : ℕ) (cost : Form K) (r : I → Form K) : Form K :=
  (3:ℕ) • (r (some (some none)) + (3*Tree.factor a) • cost)
def B (r : I → Form K) : Form K := (3:ℕ) • r none
def Z (r : I → Form K) : Form K := (4:ℕ) • r (some none)

theorem ev (h : Profile K) (b : ℕ) (f : Form K) :
    eval (b • f) h = b * eval f h := by
  simp [eval,Pi.smul_apply,Finset.mul_sum,mul_assoc]

def value (P : ℕ → Prop) (n : ℕ) : ℝ := 3*c P n/4
theorem values (P : ℕ → Prop) (n : ℕ) :
    value P n = if P n then 3/2 else 51/16 := by
  unfold value c
  split <;> norm_num

theorem identity (P : ℕ → Prop) (n a : ℕ) (cost : Form K) (r : I → Form K) (h : Profile K) :
    u n ^ 2 * eval (A a cost r) h + eval (B r) h - value P n * (u n * eval (Z r) h) =
      3 * (L P n (imageAt r h) + 3*u n ^ 2*(Tree.factor a * eval cost h)) := by
  simp only [A,B,Z,ev,eval_add,L,imageAt,value]
  push_cast
  ring

def ratio (a b z : Form K) (n : ℕ) (h : Profile K) :=
  (u n ^ 2 * eval a h + eval b h) / (u n * eval z h)

def Attains (S : Set (Profile K)) (a b z : Form K) (n : ℕ) (v : ℝ) :=
  ∃ h ∈ S, 0 < eval z h ∧ ratio a b z n h = v

theorem achieves {S : Set (Profile K)} {P : ℕ → Prop} {n : ℕ} {v : V}
    {r : I → Form K} {cost : Form K} (a : ℕ) (lift : Lift S cost r v)
    (pos : 0 < v (some none)) (eq : L P n v = 0) :
    Attains S (A a cost r) (B r) (Z r) n (value P n) := by
  obtain ⟨h,hm,hc,s,sp,hs⟩ := lift
  have z : 0 < eval (Z r) h := by
    rw [Z,ev]
    have e := congrFun hs (some none)
    change eval (r (some none)) h = s * v (some none) at e
    rw [e]
    positivity
  have hu : 0 < u n := by linarith [u_ge n]
  refine ⟨h,hm,z,(div_eq_iff (mul_pos hu z).ne').mpr ?_⟩
  apply sub_eq_zero.mp
  rw [identity,hs,hc,show L P n (s • v) = s * L P n v by
    simp only [L,Pi.smul_apply,smul_eq_mul]; ring,eq]
  ring

def Positive (f : Form K) := ∀ h : Profile K, (∀ t : Test K, 0 ≤ eval t.form h) → 0 ≤ eval f h

structure Exact (P : ℕ → Prop) (a b z : Form K) : Prop where
  signs : Positive a ∧ Positive b ∧ Positive z
  lower : ∀ n h, h ∈ admissible K → 0 < eval z h → value P n ≤ ratio a b z n h
  binary : ∀ n, Attains (binaryRaw K) a b z n (value P n)
  ranks : ∀ n (k : Type) [Field k], Attains (rankRaw K k) a b z n (value P n)

theorem from_evaluation {P : ℕ → Prop} {r : I → Form K} {cost : Form K} {a : ℕ}
    (next : ∀ n, ¬ P n → P (n+1)) (hc : Positive cost) (hr : ∀ j, Positive (r j))
    (h : Evaluates (fun b => b) (D P) a cost r) :
    Exact P (A a cost r) (B r) (Z r) := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro g hg
      rw [A,ev,eval_add,ev]
      exact mul_nonneg (by positivity) (add_nonneg (hr _ g hg) (mul_nonneg (by positivity) (hc g hg)))
    · intro g hg
      rw [B,ev]
      exact mul_nonneg (by positivity) (hr _ g hg)
    · intro g hg
      rw [Z,ev]
      exact mul_nonneg (by positivity) (hr _ g hg)
  · intro n g hg hz
    obtain ⟨nn,near,_⟩ := h.upper _ hg
    have hu : 0 < u n := by linarith [u_ge n]
    apply (le_div_iff₀ (mul_pos hu hz)).mpr
    apply sub_nonneg.mp
    rw [identity]
    exact mul_nonneg (by norm_num) (robust n nn near)
  · intro n
    obtain ⟨w,hw,pos,eq⟩ := exact_word next n
    exact achieves a (h.binary w hw) pos eq
  · intro n k _
    obtain ⟨w,hw,pos,eq⟩ := exact_word next n
    exact achieves a (h.ranks w hw k) pos eq

/-- For any c.e. set missing no two successive indices the minimum has two
explicit values. In particular the even indices can all be included and the
odd indices can carry any c.e. problem. -/
theorem two_values (P : ℕ → Prop) (re : REPred P) (next : ∀ n, ¬ P n → P (n+1)) :
    ∃ (K : Type) (_ : Fintype K) (a b z : Form K), Exact P a b z := by
  obtain ⟨Q,C,fq,fc,M,enc,fresh,ok⟩ := word_machine (D P) (language re)
  let d : Device Q C (Letter (Fin 0)) (Option (Option (Fin 0))) :=
    ⟨M,enc,fun b => b,enc (Classical.arbitrary _)⟩
  have e : D P = d.accepts := funext fun w => propext (ok w)
  have he : Evaluates (fun b => b) (D P) d.budget (defect d.table) d.rows := by
    rw [e]
    exact d.evaluates fresh
  refine ⟨Key d.table,inferInstance,_,_,_,from_evaluation next ?_ ?_ he⟩
  · intro g hg
    rw [defect,eval_sum]
    exact Finset.sum_nonneg fun t _ => hg t
  · intro j g hg
    rw [Device.rows,readRow,eval_sum]
    exact Finset.sum_nonneg fun c _ => hg _

end Amplify.U.TwoValues
