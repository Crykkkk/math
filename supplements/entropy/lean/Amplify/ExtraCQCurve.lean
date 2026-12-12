import Amplify.ExtraCQConnected

/-! Compiling the three fixed forms A, B and Z into queries over one
fixed finite schema. The hypotheses are stated directly on the scalar
expression u^2 A + B - 3 u Z. Neither a query compiler nor a list of
coefficients is given in the hypotheses. -/
namespace Amplify.CQ.Code.Curve
open Primrec
abbrev Terms := List (List ℕ)
abbrev Form := Terms × Terms
abbrev Program := Nat.Partrec.Code

def u (c : Program) : ℕ := 4 ^ (Encodable.encode c + 1)

variable {Ω : Type} [Fintype Ω]

noncomputable def form (A : Form) (μ : Law Ω) (v : ℕ → Obs Ω) :=
  score μ v (A.1.map List.toFinset) (A.2.map List.toFinset)

noncomputable def expression (A B Z : Form) (c : Program) (μ : Law Ω) (v : ℕ → Obs Ω) :=
  (u c : ℝ)^2 * form A μ v + form B μ v - 3 * (u c : ℝ) * form Z μ v

def Valid (A B Z : Form) (c : Program) :=
  ∀ {X : Type} [Fintype X] (μ : Law X) (v : ℕ → Obs X), 0 ≤ expression A B Z c μ v

def BadUniform (A B Z : Form) (c : Program) :=
  ∃ (X : Type) (_ : Fintype X) (_ : AddCommGroup X) (v : ℕ → Obs X),
    expression A B Z c (Law.uniform X) v < 0 ∧
      ∀ i x y d, Obs.rel (v i) (x+d) (y+d) ↔ Obs.rel (v i) x y

/-- A single header includes all names, even for an identically zero form. -/
def allTerms (A B Z : Form) := A.1 ++ A.2 ++ B.1 ++ B.2 ++ Z.1 ++ Z.2
def header (A B Z : Form) := (0 :: (allTerms A B Z).flatten).dedup

def rep (n : ℕ) (p : Terms) := (List.replicate n (Raw.stripEmpty p)).flatten

def mix (a b z : Terms) (c : Program) :=
  rep (u c * u c) a ++ Raw.stripEmpty b ++ rep (3 * u c) z

def input (A B Z : Form) (c : Program) : EncodedInequality :=
  (header A B Z, mix A.1 B.1 Z.2 c, mix A.2 B.2 Z.1 c)

theorem u_primrec : Primrec u :=
  (show Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) from Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
    (const 4) (Primrec.succ.comp Primrec.encode)

theorem rep_primrec (p : Terms) : Primrec (fun n => rep n p) := by
  have hs : Primrec₂ (fun _ : Unit => fun r : ℕ × List Terms =>
      Raw.stripEmpty p :: r.2) :=
    Primrec₂.mk (list_cons.comp (const _) (snd.comp snd))
  have hr : Primrec₂ (fun _ : Unit => fun n => List.replicate n (Raw.stripEmpty p)) := by
    refine (Primrec.nat_rec (const []) hs).of_eq ?_
    intro i n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact congrArg (Raw.stripEmpty p :: ·) ih
  exact list_flatten.comp (hr.comp (const ()) Primrec.id)

theorem mix_primrec (a b z : Terms) : Primrec (mix a b z) :=
  list_append.comp
    (list_append.comp ((rep_primrec a).comp (nat_mul.comp u_primrec u_primrec)) (const _))
    ((rep_primrec z).comp (nat_mul.comp (const 3) u_primrec))

theorem input_primrec (A B Z : Form) : Primrec (input A B Z) :=
  (const _).pair ((mix_primrec _ _ _).pair (mix_primrec _ _ _))

theorem mem_rep {n : ℕ} {p : Terms} {s : List ℕ} (h : s ∈ rep n p) :
    s ∈ Raw.stripEmpty p := by
  obtain ⟨l,hl,hs⟩ := List.mem_flatten.mp h
  rw [(List.mem_replicate.mp hl).2] at hs
  exact hs

theorem mix_mem {a b z : Terms} {c : Program} {s : List ℕ} (h : s ∈ mix a b z c) :
    s ≠ [] ∧ (s ∈ a ∨ s ∈ b ∨ s ∈ z) := by
  rcases List.mem_append.mp h with he | hz
  · rcases List.mem_append.mp he with ha | hb
    · obtain ⟨h1,h2⟩ := List.mem_filter.mp (mem_rep ha)
      exact ⟨of_decide_eq_true h2,.inl h1⟩
    · obtain ⟨h1,h2⟩ := List.mem_filter.mp hb
      exact ⟨of_decide_eq_true h2,.inr (.inl h1)⟩
  · obtain ⟨h1,h2⟩ := List.mem_filter.mp (mem_rep hz)
    exact ⟨of_decide_eq_true h2,.inr (.inr h1)⟩

theorem input_well (A B Z : Form) (c : Program) : (input A B Z c).WellFormed := by
  have hn {s : List ℕ} (hs : s ∈ allTerms A B Z) : ∀ i ∈ s, i ∈ header A B Z :=
    fun i hi => List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨s,hs,hi⟩))
  constructor
  · exact List.ne_nil_of_mem (show 0 ∈ header A B Z by simp [header])
  · intro s hs
    obtain ⟨h,h'⟩ := mix_mem (a := A.1) (b := B.1) (z := Z.2) (c := c) hs
    refine ⟨h,hn ?_⟩
    simp only [allTerms,List.mem_append]
    exact h'.elim (fun e => .inl (.inl (.inl (.inl (.inl e)))))
      (fun e => e.elim (fun b => .inl (.inl (.inl (.inr b)))) .inr)
  · intro s hs
    obtain ⟨h,h'⟩ := mix_mem (a := A.2) (b := B.2) (z := Z.1) (c := c) hs
    refine ⟨h,hn ?_⟩
    simp only [allTerms,List.mem_append]
    exact h'.elim (fun e => .inl (.inl (.inl (.inl (.inr e)))))
      (fun e => e.elim (fun b => .inl (.inl (.inr b))) (fun z => .inl (.inr z)))

variable (μ : Law Ω) (v : ℕ → Obs Ω)

theorem clean (p : Terms) :
    part μ.H v ((Raw.stripEmpty p).map List.toFinset) = part μ.H v (p.map List.toFinset) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    by_cases h : s = []
    · subst s
      simpa [part,Raw.stripEmpty] using ih
    · rw [show Raw.stripEmpty (s::p) = s :: Raw.stripEmpty p from
        List.filter_cons_of_pos (decide_eq_true h)]
      simpa [part] using congrArg (fun z => μ.H (s.toFinset.sup v) + z) ih

theorem rep_value (n : ℕ) (p : Terms) :
    part μ.H v ((rep n p).map List.toFinset) = (n:ℝ) * part μ.H v (p.map List.toFinset) := by
  rw [rep,List.map_flatten,List.map_replicate]
  exact (Compiler.part_repeat _ _ _ _).trans (congrArg ((n:ℝ) * ·) (clean μ v p))

theorem mix_value (a b z : Terms) (c : Program) :
    part μ.H v ((mix a b z c).map List.toFinset) =
      (u c : ℝ)^2 * part μ.H v (a.map List.toFinset) + part μ.H v (b.map List.toFinset)
        + 3 * (u c : ℝ) * part μ.H v (z.map List.toFinset) := by
  simp only [mix,List.map_append,Compiler.part_append,rep_value,clean,Nat.cast_mul,
    Nat.cast_ofNat,pow_two]

theorem input_score (A B Z : Form) (c : Program) :
    score μ v ((input A B Z c).2.1.map List.toFinset) ((input A B Z c).2.2.map List.toFinset) =
      expression A B Z c μ v := by
  simp only [input,expression,form,score,linval,mix_value]
  ring

variable {A B Z : Form}

theorem input_spec
    (hv : ∀ c, Nonhalting c → Valid A B Z c)
    (hb : ∀ c, (c.eval 0).Dom → BadUniform A B Z c) (c : Program) :
    (input A B Z c).1 = header A B Z ∧ (input A B Z c).WellFormed ∧
    (Nonhalting c → (input A B Z c).Valid) ∧
    ((c.eval 0).Dom → (input A B Z c).BadUniform) := by
  refine ⟨rfl,input_well _ _ _ _,?_,?_⟩
  · intro h X _ ν w
    rw [input_score]
    exact hv c h ν w
  · intro h
    obtain ⟨X,fin,grp,w,hn,hr⟩ := hb c h
    refine ⟨X,fin,grp,w,?_,hr⟩
    rw [input_score]
    exact hn

theorem fixed_reduction
    (hv : ∀ c, Nonhalting c → Valid A B Z c)
    (hb : ∀ c, (c.eval 0).Dom → BadUniform A B Z c) :
    ∃ g : Program → Instance, Primrec g ∧ ∀ c,
      (schema (header A B Z)).Fits (g c) ∧ Restricted (g c) ∧
      (Nonhalting c → BagLe (g c)) ∧ ((c.eval 0).Dom → ¬ SetLe (g c)) :=
  fixed_schema_reduction (input_primrec A B Z) (input_spec hv hb)

theorem fixed_hard
    (hv : ∀ c, Nonhalting c → Valid A B Z c)
    (hb : ∀ c, (c.eval 0).Dom → BadUniform A B Z c)
    {P : Instance → Prop}
    (yes : ∀ w, (schema (header A B Z)).Fits w → Restricted w → BagLe w → P w)
    (no : ∀ w, (schema (header A B Z)).Fits w → Restricted w → ¬ SetLe w → ¬ P w) :
    CoREHard P :=
  fixed_schema_hard (input_primrec A B Z) (input_spec hv hb) yes no

end Amplify.CQ.Code.Curve
