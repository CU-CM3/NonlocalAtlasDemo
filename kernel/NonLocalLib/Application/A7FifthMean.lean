module

public import NonLocalLib.Application.A7FifthSigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Uniformity of the mass limit for heat evolution

The rescaled frequency error is dominated by twice the L¹ norm
times the heat multiplier, independently of time.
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

def signedError (a A : ℝ) (u : State X) (t : ℝ) (ξ : X) :=
  ‖scaledHeat a A u t ξ - wave u 0 * multiplier a A ξ‖

theorem integrable_multiplier [Nontrivial X] (ha : 0 < a) (hA : 0 < A) :
    Integrable (multiplier (X:=X) a A) :=
  (exponential_integrable X ha hA).ofReal

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem norm_multiplier (a A : ℝ) (ξ : X) :
    ‖multiplier a A ξ‖ = exp (-(A * ‖ξ‖ ^ a)) := by
  rw [multiplier,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

theorem scaledHeat_integrable [Nontrivial X] (ha : 0 < a) (hA : 0 < A) (u : State X) (t : ℝ) :
    Integrable (scaledHeat a A u t) := by
  have hw := (wave_continuous u).measurable
  refine ((exponential_integrable X ha hA).mul_const ‖u‖).mono' ?_ ?_
  · unfold scaledHeat multiplier
    fun_prop
  filter_upwards with ξ
  rw [scaledHeat,norm_mul,norm_multiplier]
  exact mul_le_mul_of_nonneg_left (wave_bound _ _) (exp_pos _).le

theorem signed_tendsto [Nontrivial X] (ha : 0 < a) (hA : 0 < A) (u : State X) :
    Tendsto (fun t => ∫ ξ, signedError a A u t ξ) atTop (𝓝 0) := by
  rw [← integral_zero (μ:=volume) X ℝ]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ : X => exp (-(A * ‖ξ‖ ^ a)) * (2 * ‖u‖))
  · filter_upwards with t
    exact ((scaledHeat_integrable ha hA u t).sub
      ((integrable_multiplier ha hA).const_mul (wave u 0))).norm.aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with ξ
    rw [signedError,Real.norm_of_nonneg (norm_nonneg _),scaledHeat,
      mul_comm (wave u 0),← mul_sub,norm_mul,norm_multiplier]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (wave_bound _ _) (wave_bound _ _))
  · exact (exponential_integrable X ha hA).mul_const _
  · filter_upwards with ξ
    have hc := ((wave_continuous u).tendsto 0).comp (zoom_zero ha ξ)
    have he := ((hc.const_mul (multiplier a A ξ)).sub_const (wave u 0 * multiplier a A ξ)).norm
    rwa [mul_comm _ (wave u 0),sub_self,norm_zero] at he

#print axioms signed_tendsto

end NonLocalLib.Application.A7.Fifth
