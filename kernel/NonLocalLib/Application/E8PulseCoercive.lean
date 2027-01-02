module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Pure energy controls the state by exterior interaction
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

def margin (α c : ℝ) := c * (3:ℝ)^(-α-1)

theorem margin_pos (α : ℝ) (hc : 0 < c) : 0 < margin α c := by
  unfold margin
  positivity

theorem region (ha : 0 < α) (hc : 0 < c) {x y : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (2:ℝ) 3) :
    margin α c ≤ kernel α c (x,y) := by
  unfold margin kernel
  apply mul_le_mul_of_nonneg_left _ hc.le
  dsimp
  rw [abs_of_neg (by linarith [hx.2,hy.1] : x-y < 0)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.2,hy.1]) (by linarith [hx.1,hy.2])
    (by linarith)

theorem control (ha : 0 < α) (hc : 0 < c) (u : H) (hu : u ∈ V α c) :
    margin α c * ‖u‖^2 ≤ energy (kernel α c) u := by
  have hu' := L2.integrable_inner (𝕜 := ℝ) u u
  have hi := hu.2
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul,energy,integral_prod _ hi]
  apply integral_mono_ae (hu'.const_mul _) hi.integral_prod_left
  filter_upwards [hu.1,hi.prod_right_ae] with x hx hi'
  rw [Real.inner_apply]
  let m := margin α c * (u x*u x)
  have hm : (∫ _ in Ioo (2:ℝ) 3, m) = m := by
    rw [setIntegral_const,Real.volume_real_Ioo]
    norm_num
  rw [← show (∫ _ in Ioo (2:ℝ) 3, m) = margin α c * (u x*u x) from hm]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioo (2:ℝ) 3) hi'
    (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (nonneg _ hc _)))
  apply integral_mono_ae (integrable_const _) hi'.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hu.1] with y hy hy'
  rw [integrand,hy' (by intro h; linarith [hy.1,h.2]),sub_zero]
  dsimp only [m]
  rw [← sq,mul_comm]
  by_cases hd : x ∈ Ioo (0:ℝ) 1
  · exact mul_le_mul_of_nonneg_left (region ha hc hd hy) (sq_nonneg _)
  · simp [hx hd]

end NonLocalLib.Application.E8.Pulse
