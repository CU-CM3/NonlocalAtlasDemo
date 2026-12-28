module

public import NonLocalLib.Application.H4FifthGraphLaplace
public import NonLocalLib.Application.H4FifthFractional
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The singular term for order one half
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
variable {β t a : ℝ}

theorem half_value (ht : 0 < t) :
    kernel (1/2) t = 1 / Real.sqrt (Real.pi*t) := by
  rw [kernel,ite_eq_left ht,show (1:ℝ)-1/2 = 1/2 by norm_num,Real.Gamma_one_half_eq,
    Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,Real.sqrt_mul Real.pi_pos.le]
  ring

theorem half_cont (ht : 0 < t) : ContinuousAt (kernel (1/2)) t := by
  have hh : ContinuousAt (fun s => 1 / Real.sqrt (Real.pi*s)) t :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id).sqrt
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
  exact hh.congr ((lt_mem_nhds ht).mono fun _ hs => (half_value hs).symm)

omit [CompleteSpace E] in
theorem forcing_good (y : E) : Good (fun t => kernel (1/2) t • y) := by
  intro a ha
  refine (((kernel_good (β:=1/2) (by norm_num)) a ha).smul_const y).congr ?_
  filter_upwards with t
  exact (smul_smul _ _ y).symm

theorem forcing_lap (y : E) (ha : 0 < a) :
    lap a (fun t => kernel (1/2) t • y) = (a^((1:ℝ)/2-1)) • y := by
  rw [← kernel_transform (by norm_num : (1:ℝ)/2 < 1) ha,lap,lap,← integral_smul_const]
  simp only [weighted,smul_smul,smul_eq_mul]

omit [CompleteSpace E] in
theorem half_algebra (x y z : E) (ha : 0 < a) :
    a • ((a^((1:ℝ)/2-1)) • z) - x - (a^((1:ℝ)/2-1)) • y =
      (a^((1:ℝ)/2-1)) • ((a^((1:ℝ)/2)) • ((a^((1:ℝ)/2)) • z - x) - y) := by
  have hh : a^((1:ℝ)/2) * a^((1:ℝ)/2) = a := by
    rw [← Real.rpow_add ha,show (1:ℝ)/2+1/2 = 1 by norm_num,Real.rpow_one]
  have hk : a^((1:ℝ)/2-1) * a^((1:ℝ)/2) = 1 := by
    rw [Real.rpow_sub_one ha.ne',div_mul_eq_mul_div,hh,div_self ha.ne']
  rw [smul_sub,smul_sub,smul_smul (a^((1:ℝ)/2)) (a^((1:ℝ)/2)),hh,smul_sub,
    smul_smul (a^((1:ℝ)/2-1)) (a^((1:ℝ)/2)),hk,one_smul,smul_comm]

#print axioms half_value

end NonLocalLib.Application.H4.Fifth
