module

public import NonLocalLib.Application.A7FifthWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Matching the volume factor and taking the limit
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

variable [Nontrivial X]

theorem scaled_integrable (h : Law J) (ha : 0 < a) (hA : 0 < A)
    (hr : LocalBound J a A r) (ht : 0 < t) :
    Integrable (lowCoefficient J a A r t) := by
  have hD := exponential_integrable X ha (half_pos hA)
  refine (hD.const_mul 2).mono'
    (((inside_measurable h a A r t).comp (measurable_const.smul measurable_id)).aestronglyMeasurable)
    ?_
  filter_upwards [volume.ae_ne (0:X)] with ξ hξ
  rw [Real.norm_eq_abs,lowCoefficient,abs_of_nonneg (inside_nonneg _ _ _ _ _ _)]
  exact low_bound ha hA hr ht hξ

theorem inside_limit (h : Law J) (ha : 0 < a) (hA : 0 < A) (g : Expansion J a A)
    (hr : 0 < r) (hc : LocalBound J a A r) :
    Tendsto (fun t => ∫ ξ, lowCoefficient J a A r t ξ) atTop (𝓝 0) := by
  have hD := exponential_integrable X ha (half_pos hA)
  rw [← integral_zero (μ:=volume) X ℝ]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ : X => 2 * exp (-(A/2 * ‖ξ‖ ^ a)))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (scaled_integrable h ha hA hc ht).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    filter_upwards [volume.ae_ne (0:X)] with ξ hξ
    rw [Real.norm_eq_abs,lowCoefficient,abs_of_nonneg (inside_nonneg _ _ _ _ _ _)]
    exact low_bound ha hA hc ht hξ
  · exact hD.const_mul 2
  · filter_upwards [volume.ae_ne (0:X)] with ξ hξ
    exact low_tendsto g ha hr hξ

omit [Nontrivial X] in
theorem change_volume (J : X → ℝ) (a A r : ℝ) (ht : 0 < t) :
    (∫ ξ, lowCoefficient J a A r t ξ) =
      t ^ ((finrank ℝ X:ℝ) / a) * (∫ ξ, inside J a A r t ξ) := by
  rw [show (∫ ξ, lowCoefficient J a A r t ξ) = _ from
    Measure.integral_comp_inv_smul_of_nonneg volume (inside J a A r t) (zoom_pos a ht).le]
  rw [smul_eq_mul,zoom,← Real.rpow_mul_natCast ht.le]
  congr 2
  ring

#print axioms inside_limit
#print axioms change_volume

end NonLocalLib.Application.A7.Fifth
