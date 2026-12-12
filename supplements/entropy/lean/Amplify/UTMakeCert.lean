import Amplify.UTCert

/-! Constructing a finite rank certificate over the original field. -/
noncomputable section
namespace Amplify.U.Restrict
open Classical Finset Module
variable {K k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem decompose (v : K → Submodule k V) (s : Finset K) (x : V) (hx : x ∈ s.sup v) :
    ∃ f : K → V, (∀ i, f i ∈ v i) ∧ ∑ i ∈ s, f i = x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [sup_empty,Submodule.mem_bot] at hx
    exact ⟨fun _ => 0,fun i => (v i).zero_mem,by simp [hx]⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨f,mem,eq⟩ := ih z hz
    refine ⟨fun j => if j = i then y else f j,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simpa [h] using hy
      · simpa [h] using mem j
    · rw [sum_insert hi,if_pos rfl,← eq]
      congr 1
      apply sum_congr rfl
      exact fun j hj => if_neg (fun e : j = i => hi (e ▸ hj))

variable [FiniteDimensional k V]

def vector (p : Submodule k V) (j : Fin (finrank k p)) : V :=
  (finBasis k p j).val

theorem coords (p : Submodule k V) :
    ∃ f : V →ₗ[k] (Fin (finrank k p) → k),
      (∀ x ∈ p, ∑ l, f x l • vector p l = x) ∧
      (∀ j l, f (vector p j) l = if j = l then 1 else 0) := by
  let b := finBasis k p
  obtain ⟨f,hf⟩ := b.equivFun.toLinearMap.exists_extend
  have e (x : p) : f x.val = b.equivFun x := LinearMap.congr_fun hf x
  refine ⟨f,?_,?_⟩
  · intro x hx
    have h := congrArg p.subtype (b.sum_equivFun ⟨x,hx⟩)
    simp only [map_sum,map_smul,Submodule.subtype_apply] at h
    rw [show f x = b.equivFun ⟨x,hx⟩ from e ⟨x,hx⟩]
    exact h
  · intro j l
    exact (congrFun (e (b j)) l).trans (b.equivFun_self j l)

theorem make (v : K → Submodule k V) :
    ∃ c : Cert K (fun s => finrank k ↥(s.sup v)) (finrank k V) k, c.Valid := by
  let p (s : Finset K) := s.sup v
  let e := finBasis k V
  choose f expand dual using fun s => coords (p s)
  choose pieces inside split using fun s j => decompose v s (vector (p s) j)
    (finBasis k (p s) j).property
  refine ⟨⟨fun s j => e.equivFun (vector (p s) j), fun s z => f s (e z),
      fun s i j => f s (vector (p {i}) j),fun s i j => f {i} (pieces s j i)⟩,?_,?_,?_⟩
  · intro s j l
    have h := congrArg (f s) (e.sum_equivFun (vector (p s) j))
    simp only [map_sum,map_smul] at h
    have eq := congrFun h l
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,dual] at eq
    exact eq
  · intro s i hi j z
    have mem : vector (p {i}) j ∈ p s := by
      have sub : p {i} ≤ p s := by simpa [p] using (le_sup (f:=v) hi)
      exact sub (finBasis k (p {i}) j).property
    have h := congrArg e.equivFun (expand s _ mem)
    simp only [map_sum,map_smul] at h
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun h.symm z
  · intro s j z
    have eq : (∑ i ∈ s, ∑ l, f {i} (pieces s j i) l • vector (p {i}) l) =
        vector (p s) j := by
      refine Eq.trans (sum_congr rfl ?_) (split s j)
      intro i _
      exact expand {i} _ (by simpa [p] using inside s j i)
    have h := congrArg e.equivFun eq
    simp only [map_sum,map_smul] at h
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun h.symm z

end Amplify.U.Restrict
