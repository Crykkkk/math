import Amplify.USBounds
import Amplify.UMSection

/-! From a point of a live tree to a bounded lift. At depth n the
denominator is 4^n, while all discarded slots together are O(2^n). -/
noncomputable section
namespace Amplify.U.Stream
open Classical Filter Topology
variable {Q A J : Type} [Fintype Q] [Fintype A] [Fintype J]
set_option synthInstance.maxSize 2048

private theorem half_limit :
    Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem points (d : Dev Q A J) (fresh : Fixed.Fresh d.M) {x : J → ℝ}
    (h : x ∈ Body d.accepts) :
    SectionLift (table d) (entropyCone (Key (table d))) (read d)
      (fun i => i.elim 1 x) (2 * budget Q J) ∧
    ∀ (k : Type) [Field k], SectionLift (table d) (rankCone (Key (table d)) k) (read d)
      (fun i => i.elim 1 x) (2 * budget Q J) := by
  choose v len ok cube using h
  let r := fun n => runs d (v n) fresh (ok n)
  let scale := fun n : ℕ => (2:ℕ)^(2*n)
  let R := fun n => (r n).flow.routes
  have cp (j : J) : Tendsto (fun n => corner (v n) j) atTop (𝓝 (x j)) := by
    have low : ∀ n, x j - (1/2:ℝ)^n ≤ corner (v n) j := by
      intro n
      have p := (cube n j).2
      rw [len] at p
      linarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds low
      (fun n => (cube n j).1)
    simpa using (tendsto_const_nhds (x:=x j)).sub half_limit
  apply PartialRoutes.limit R scale (read d) (fun i => i.elim 1 x) (budget Q J)
    (fun n => by unfold scale; positivity)
  · intro i
    cases i with
    | none =>
      refine (tendsto_const_nhds (x:=(1:ℝ))).congr' (Eventually.of_forall ?_)
      intro n
      change 1 = ((r n).flow.routes.count (read d none):ℝ) / scale n
      rw [(r n).counts]
      simp [amount,root_mass,len,scale]
    | some j =>
      refine (cp j).congr' (Eventually.of_forall ?_)
      intro n
      change corner (v n) j = ((r n).flow.routes.count (read d (some j)):ℝ) / scale n
      rw [(r n).counts,amount,Option.elim_some,root_coord,len]
      simp [scale]
  · intro n
    have p := (r n).frame_bound
    rw [len] at p
    exact_mod_cast p
  · let b := Fintype.card (Instr Q A J) * 3
    have lim : Tendsto (fun n => (b:ℝ)*(1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using half_limit.const_mul (b:ℝ)
    apply squeeze_zero (fun n => by positivity) _ lim
    intro n
    have p := (r n).lost_bound
    rw [len] at p
    have q : ((R n).lost:ℝ) ≤ (b:ℝ)*2^n := by exact_mod_cast p
    apply le_trans (div_le_div_of_nonneg_right q (by positivity : (0:ℝ) ≤ ↑(scale n)))
    simp only [scale,two_mul,pow_add,one_div,inv_pow]
    apply le_of_eq
    field_simp
    simp [sq]

def BoundedImage (d : Dev Q A J) (S : Set (Profile (Key (table d)))) :=
  IsCompact (sectionSet (table d) S (read d) (2 * budget Q J)) ∧
    output (table d) (read d) '' sectionSet (table d) S (read d) (2 * budget Q J) =
      convexHull ℝ (Body d.accepts)

theorem bounded_images (d : Dev Q A J) (fresh : Fixed.Fresh d.M) :
    BoundedImage d (entropyCone (Key (table d))) ∧
    ∀ (k : Type) [Field k], BoundedImage d (rankCone (Key (table d)) k) := by
  constructor
  · exact section_eq _ _ _ _ _ (P:=entropyRaw _) rfl (fun _ h => Or.inl h)
      (fun _ h z m => upper_mem d (Or.inl h) z m) (fun _ h => (points d fresh h).1)
  · intro k f
    exact section_eq _ _ _ _ _ (P:=rankRaw _ k) rfl (fun _ h => Or.inr ⟨k,f,h⟩)
      (fun _ h z m => upper_mem d (Or.inr ⟨k,f,h⟩) z m) (fun _ h => (points d fresh h).2 k)

end Amplify.U.Stream
