import Amplify.UTPulse

/-! The body of the marked tree lies on the parabola. At every positive
mark the fiber is exactly the body of the selected excluded-prefix tree. -/
noncomputable section
namespace Amplify.U.Stream
open Classical Select Filter Topology
variable {J : Type} {E : Programs J} {i : ℕ} {w : Tags J} {j : Slots J}

theorem Pulse.corner_eq (p : Pulse w j i) :
    corner w j = if i < w.length then (mark i:ℝ) else 0 := by
  induction w generalizing i with
  | nil => simp
  | cons b w ih =>
    have first : b j = true ↔ 0 = i := p 0 (by simp)
    rw [corner_cons,List.length_cons]
    cases i with
    | zero =>
      have tail : Pulse w j w.length := by
        intro n l
        have a := p (n+1) (by simp [l])
        simpa [l.ne] using a
      rw [ih tail]
      simp [first,mark]
    | succ i =>
      have tail : Pulse w j i := by
        intro n l
        simpa using p (n+1) (by simp [l])
      rw [ih tail,mark_succ]
      by_cases h : i < w.length <;> simp [h,first]

theorem Pulse.mark_interval (p : Pulse w j i) :
    corner w j ≤ (mark i:ℝ) ∧ (mark i:ℝ) ≤ corner w j + (1/2:ℝ)^w.length := by
  rw [p.corner_eq]
  split
  next => exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  next h =>
    refine ⟨(mark_pos i).le,?_⟩
    rw [zero_add,mark]
    push_cast
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem square_mark (i : ℕ) : (mark (2*i+1):ℝ) = (mark i:ℝ)^2 := by
  unfold mark
  push_cast
  rw [← pow_mul,show 2*i+1+1=(i+1)*2 by omega]

theorem attach_cube {u : List (J → Bool)} {x : J → ℝ} (m : x ∈ cube u) (i : ℕ) :
    attach i x ∈ cube (put i u) := by
  obtain ⟨a,b⟩ := pulses i u
  rintro (_|(_|j))
  · exact a.mark_interval
  · simpa only [square_mark] using b.mark_interval
  · have eq := payload_corner (put i u) j
    rw [payload_put] at eq
    rw [← eq,put_length]
    exact m j

theorem attach_body {x : J → ℝ} (h : x ∈ Body (E i)) : attach i x ∈ Body (exclude E) := by
  intro n
  obtain ⟨u,l,g,m⟩ := h n
  exact ⟨put i u,by rw [put_length,l],put_good g,attach_cube m i⟩

variable {y : Slots J → ℝ}

theorem Pulse.close (p : Pulse w j i) (h : y ∈ cube w) :
    |(mark i:ℝ) - y j| ≤ (1/2:ℝ)^w.length := by
  rw [abs_le]
  constructor <;> linarith only [p.mark_interval,h j]

theorem Body.tower (h : y ∈ Body (exclude E)) :
    ∃ f : ℕ → ℕ,
      Tendsto (fun n => (mark (f n):ℝ)) atTop (𝓝 (y none)) ∧
      Tendsto (fun n => (mark (f n):ℝ)^2) atTop (𝓝 (y (some none))) ∧
      ∀ n, f n < n → lower y ∈ layer (E (f n)) n := by
  have stage (n : ℕ) : ∃ i, |(mark i:ℝ) - y none| ≤ (1/2:ℝ)^n ∧
      |(mark i:ℝ)^2 - y (some none)| ≤ (1/2:ℝ)^n ∧
      (i < n → lower y ∈ layer (E i) n) := by
    obtain ⟨w,rfl,g,m⟩ := h n
    obtain ⟨i,a,b,e⟩ := parse g.self
    exact ⟨i,a.close m,by simpa only [square_mark] using b.close m,
      fun l => ⟨payload w,payload_length w,e l,payload_cube m⟩⟩
  choose f a b g using stage
  have lim : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨f,?_,?_,g⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact a n) lim
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact b n) lim

theorem Body.parabola (h : y ∈ Body (exclude E)) : y (some none) = (y none)^2 := by
  obtain ⟨f,a,b,_⟩ := Body.tower h
  exact tendsto_nhds_unique b (a.pow 2)

theorem Body.fiber (h : y ∈ Body (exclude E)) (e : y none = (mark i:ℝ)) :
    lower y ∈ Body (E i) := by
  obtain ⟨f,a,_,b⟩ := Body.tower h
  rw [e] at a
  have lim : Tendsto (fun n => ((mark (f n):ℝ) - (mark i:ℝ))^2) atTop (𝓝 0) := by
    simpa using (a.sub_const (mark i:ℝ)).pow 2
  have const : ∀ᶠ n in atTop, f n = i := by
    have pos := mark_pos i
    filter_upwards [lim.eventually_lt_const (show 0 < (mark i:ℝ)^2/4 by positivity)] with n hn
    exact by_contra fun ne => hn.not_ge (mark_gap ne)
  apply Body.of_longer
  intro n
  obtain ⟨m,em,hm,hi⟩ := (const.and ((eventually_ge_atTop n).and (eventually_gt_atTop i))).exists
  have r := b m (by rwa [em])
  rw [em] at r
  obtain ⟨w,l,g,p⟩ := r
  exact ⟨w,by omega,g,p⟩

theorem attach_mem {x : J → ℝ} : attach i x ∈ Body (exclude E) ↔ x ∈ Body (E i) :=
  ⟨fun h => Body.fiber h (i:=i) rfl,attach_body⟩

end Amplify.U.Stream
