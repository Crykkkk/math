import Amplify.Transport

/-! One step of the amplification argument. These estimates use submodularity
only. The constant is independent of the machine, tape length, and law. -/
noncomputable section
namespace Amplify
variable {Q A L : Type} [SemilatticeSup L] [OrderBot L]
variable {H : L → ℝ} {ε : ℝ} {t : ℕ} {z : ℤ} {x : Config Q A}
  {T : Tape Q A L} {M : Machine Q A} {a : Act Q A}

theorem sum_three (g : Col → ℝ) : ∑ c : Col, g c = g 0 + g 1 + g 2 := by
  have e : (Finset.univ : Finset Col) = {0,1,2} := by decide
  rw [e]; simp [add_assoc]

theorem twice (f : Col → ℝ) :
    ∑ c : Col, (f (first c) + f (second c)) = 2 * ∑ c : Col, f c := by
  rw [sum_three, sum_three]
  simp [first,second]
  ring

namespace Local
variable [Fintype Q] [Fintype A] (ok : Local M T H ε t) (sh : Shannon H) (nn : 0 ≤ ε)
include ok sh nn

theorem target (p : Located t z x) (act : M.action x.guard = some a) (c : Col) :
    T.bits H z x (first c) + T.bits H z x (second c) ≤
      T.bits H (z+offset a.s) (x.move a) c + 32*((t:ℝ)+2)*ε := by
  let E := T.evPair z x c
  let G := T.allMasks t z x.guard a c
  let X := src (T.u z) c
  let Y := T.u (z+offset a.s) (.frame c)
  let F := T.ev (z+offset a.s) (x.move a) c
  have charge := sh.mask_cost (T.src_mem p.head c) G E
  have pass := sh.transmit X Y E F G
  have root := ok.root z p.head _ _ c act
  have hE : guardPair (T.u z) x.guard c ≤ E := T.pair_guard _ _ _
  have hG : T.e z a.s (.t x.guard c) ≤ G := le_sup_left.trans (T.center_mem p a c)
  have dec := sh.charge root.decode (sup_le (sup_le
      ((hE.trans le_sup_left).trans le_sup_left) le_sup_right)
      ((hG.trans le_sup_right).trans le_sup_left) : _ ≤ (E ⊔ G) ⊔ Y)
  change _ ≤ condH H Y F + _
  linarith only [charge,pass,dec,ok.sources_lb sh nn p c,
    ok.masks_mi sh nn p a act c,ok.evPair_cost sh nn p c,ok.ev_transport sh nn p act c,
    nn,mul_nonneg (Nat.cast_nonneg t) nn]

theorem double (p : Located t z x) (act : M.action x.guard = some a) :
    2 * T.total H z x - 96*((t:ℝ)+2)*ε ≤ T.total H (z+offset a.s) (x.move a) := by
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => ok.target sh nn p act c)
  rw [twice (T.bits H z x), Finset.sum_add_distrib,
    sum_three (fun _ : Col => 32*((t:ℝ)+2)*ε)] at all
  unfold Tape.total
  linarith only [all]

end Local
end Amplify
