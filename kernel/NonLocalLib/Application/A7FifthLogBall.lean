module

public import NonLocalLib.Application.A7FifthLogBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Convergence of the logarithmic inner integral

Dominated convergence and the Jacobian give the exact volume factor
for the scale √(t log t).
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

variable {c : ℝ}

theorem log_inside [Nontrivial X] (h : Law J) (hc : 0 < c) (g : logExpansion J c)
    (hr : 0 < r) (hb : LogBound J c r) :
    Tendsto (fun t => (t * log t) ^ ((finrank ℝ X:ℝ)/2) *
      (∫ ξ, inside J 2 (logHeat c * log t) r t ξ)) atTop (𝓝 0) := by
  have inside_lim : Tendsto (fun t => ∫ ξ, lowLog J c r t ξ) atTop (𝓝 0) := by
    rw [← integral_zero (μ:=volume) X ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (envelope c)
    · filter_upwards with t
      exact ((inside_measurable h 2 (logHeat c * log t) r t).comp
        (measurable_const.smul measurable_id)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (exp 1)] with t ht
      filter_upwards [volume.ae_ne (0:X)] with ξ hx
      rw [Real.norm_of_nonneg (show 0 ≤ lowLog J c r t ξ from inside_nonneg _ _ _ _ _ _)]
      exact log_bound h hc hb ht hx
    · exact envelope_integrable hc
    filter_upwards [volume.ae_ne (0:X)] with ξ hx
    have hl := (((g.scaled hx).neg.rexp).sub_const (exp (-(c/2 * (2*π*‖ξ‖)^2)))).abs
    rw [sub_self,abs_zero] at hl
    refine hl.congr' ?_
    filter_upwards [(to_zero ξ).eventually (Metric.ball_mem_nhds _ hr),
      eventually_gt_atTop (1:ℝ)] with t he ht
    rw [lowLog,inside,indicator_of_mem he,delta,log_heat_eq c ht]
  refine inside_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp := mul_pos (zero_lt_one.trans ht) (log_pos ht)
  rw [show (∫ ξ, lowLog J c r t ξ) = _ from
    Measure.integral_comp_inv_smul_of_nonneg volume (inside J 2 (logHeat c * log t) r t)
      (scale_pos ht).le]
  rw [smul_eq_mul,scale,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
  congr 2
  ring

#print axioms log_inside

end NonLocalLib.Application.A7.Fifth
