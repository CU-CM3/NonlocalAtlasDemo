module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · an endpoint cost dominating every linear L² modulus
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

theorem impossible {K : ℝ} (hc : 0 < c) (ha : 1/2 < α)
    (h : ∀ r : ℝ, 0 < r → r < 1 → c*r^(1-α) ≤ K*Real.sqrt r) : False := by
  have hp : 0 < α-1/2 := by linarith
  have ht : Tendsto (fun r : ℝ => r^(α-1/2)) (𝓝[>] 0) (𝓝 0) := by
    have he := (Real.continuousAt_rpow_const 0 _ (.inr hp.le)).continuousWithinAt
      (s := Ioi 0)
    simpa only [ContinuousWithinAt,Real.zero_rpow hp.ne'] using he
  have he : c ≤ K*0 := by
    apply ge_of_tendsto (ht.const_mul K)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with r hr hr'
    have h0 : 0 < r := hr
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos h0 (1-α))
    rw [mul_assoc K,← Real.rpow_add h0,show α-1/2+(1-α) = (1:ℝ)/2 by ring,← Real.sqrt_eq_rpow]
    exact h r h0 hr'
  linarith

end NonLocalLib.Application.B8.Jump
