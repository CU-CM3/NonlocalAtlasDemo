module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpPulses
public import NonLocalLib.Kernel.JumpFormNormalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · arbitrarily large Rayleigh quotients on the actual unit interval
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

theorem unbounded (ha : 0 < α) (ha' : α < 1) (hc : 0 < c) :
    Unbounded (volume : Measure ℝ) (Ioo 0 1) (kernel α c) := by
  intro ρ hρ
  have hs := scale_pos hc ha ha'
  have ht : Tendsto (fun r : ℝ => r^α) (𝓝[>] 0) (𝓝 0) := by
    have he := (Real.continuousAt_rpow_const 0 _ (.inr ha.le)).continuousWithinAt (s := Ioi 0)
    simpa only [ContinuousWithinAt,Real.zero_rpow ha.ne'] using he
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ r^α < ρ*scale α c := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      ht.eventually (gt_mem_nhds (mul_pos hρ hs))] with r hr hr' hk
    exact ⟨hr,hr',hk⟩
  obtain ⟨r,hr,hr',hk⟩ := he.exists
  obtain ⟨hv,hv'⟩ := admissible ha ha' hc le_rfl hr hr'.le
  refine ⟨pulse 0 r,hv,?_⟩
  rw [mass hr,Real.sq_sqrt hr.le,hv',sub_zero]
  have hj := mul_lt_mul_of_pos_right hk (Real.rpow_pos_of_pos hr (1-α))
  rw [← Real.rpow_add hr,add_sub_cancel,Real.rpow_one] at hj
  exact hj.trans_eq (mul_assoc _ _ _)

end NonLocalLib.Application.B8.Jump
