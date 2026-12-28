module

public import NonLocalLib.Application.H4FifthGaussianTransform
public import NonLocalLib.Application.H4FifthDilation
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The folded normal law of the inverse clock at half order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}

open ProbabilityTheory Real

namespace Fold

theorem law_integral (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    (∫ z : ℝ, exp (-a * (r / |z|)^2) ∂gaussianReal 0 2) = exp (-(a^((1:ℝ)/2))*r) := by
  have he (z : ℝ) : gaussianPDFReal 0 2 z = 1/(2*√π) * exp (-(z^2)/4) := by
    rw [gaussianPDFReal]
    norm_num only [NNReal.coe_ofNat,sub_zero]
    rw [show 2*π*2 = 2^2*π by ring,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (2:ℝ≥0) ≠ 0)]
  simp only [he,smul_eq_mul,mul_assoc]
  change (∫ z, 1/(2*√π) * pair a r z) = _
  rw [integral_const_mul,twice ha hr,← Real.sqrt_eq_rpow,neg_mul]
  have hs : 0 < √π := by positivity
  field_simp

theorem normal_positive : ∀ᵐ z ∂gaussianReal 0 2, 0 < |z| := by
  rw [ae_iff]
  apply gaussianReal_absolutelyContinuous 0 (by norm_num : (2:ℝ≥0) ≠ 0)
  apply measure_mono_null _ (measure_singleton (μ:=volume) (0:ℝ))
  intro z hz
  exact Classical.byContradiction fun he => hz (abs_pos.mpr he)

end Fold

namespace Stable

variable (H : Stable P U (1/2))
include H

theorem unit_fold :
    P.map (fun ω => inverse (U ω) 1) = (gaussianReal 0 2).map abs := by
  apply H.compare zero_lt_one (show Measurable (abs : ℝ → ℝ) from continuous_abs.measurable) Fold.normal_positive
  intro r hr
  refine H.tail zero_lt_one hr (Z:=fun z => (r / |z|)^2) (by fun_prop)
    (Eventually.of_forall fun z => sq_nonneg _) (fun _ ha => Fold.law_integral ha hr) ?_
  filter_upwards [Fold.normal_positive] with z hz
  rw [sq_lt_one_iff_abs_lt_one,abs_of_pos (div_pos hr hz),div_lt_one hz]

-- claim: H4-t4-1@1
/-- Equality in law used in (4.2), with Brownian variance 2t.
The stable clock is specified by its Laplace exponent. -/
theorem folded (ht : 0 < t) :
    P.map (fun ω => inverse (U ω) t) = (gaussianReal 0 (2*t).toNNReal).map abs := by
  have he : (gaussianReal 0 2).map (√t * ·) = gaussianReal 0 (2*t).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext
    rw [NNReal.coe_mul,NNReal.coe_mk,Real.sq_sqrt ht.le,Real.coe_toNNReal _ (by positivity)]
    norm_num
    ring
  have h := congrArg (Measure.map (√t * ·)) H.unit_fold
  rw [Measure.map_map (by fun_prop) (H.meas _),Measure.map_map (by fun_prop)
    (show Measurable (abs : ℝ → ℝ) from continuous_abs.measurable)] at h
  rw [H.rescale ht,← Real.sqrt_eq_rpow,← he,Measure.map_map (show Measurable (abs : ℝ → ℝ) from continuous_abs.measurable) (by fun_prop)]
  refine h.trans ?_
  exact congrArg (Measure.map · (gaussianReal 0 2)) (funext fun z => by
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg (sqrt_nonneg t)])

#print axioms folded

end Stable

end NonLocalLib.Application.H4.Fifth
