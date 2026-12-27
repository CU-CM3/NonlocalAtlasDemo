module

public import NonLocalLib.Application.H7SideBetaMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrability of the two singular factors before changing order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}

namespace Slide
variable (S : Slide H)

theorem tri_meas (p q : ℝ) : Measurable (Function.uncurry (tri p q)) := by
  have he : Function.uncurry (tri p q) =
      {y : ℝ × ℝ | y.1 < y.2}.indicator
        (fun y => kernel p y.1 * kernel q (y.2-y.1)) := by
    funext y
    simp only [Function.uncurry,tri,Set.indicator_apply,mem_Ioi,mem_ofPred_eq]
  rw [he]
  apply Measurable.indicator _ (measurableSet_lt measurable_fst measurable_snd)
  unfold kernel
  fun_prop

theorem tri_mass (p : ℝ) (hq : 0 < q) (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ y, ‖tri p q t y‖ ∂segment) = kernel p t * ((1-t)^q/q) := by
  have he : (fun y => ‖tri p q t y‖) = tri p q t := by
    funext y
    unfold tri
    rw [Set.indicator_apply]
    split
    · next hy =>
        exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt hy)) _))
    exact norm_zero
  rw [he]
  unfold tri segment
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,max_eq_right ht.1.le,
    ← intervalIntegral.integral_of_le ht.2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right,sub_self,kernel_mass hq]

theorem tri_prod (hp : 0 < p) (hq : 0 < q) :
    Integrable (Function.uncurry (tri p q)) (segment.prod segment) := by
  apply (integrable_prod_iff (tri_meas p q).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact tri_int p hq ht
  have hc : Continuous (fun t : ℝ => (1-t)^q/q) :=
    ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (hq.le))).div_const _
  apply Integrable.congr ((kernel_int hp 0 1).mul_continuousOn hc.continuousOn).1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (tri_mass p hq ht).symm

end Slide

end NonLocalLib.Application.H7.OneSided
