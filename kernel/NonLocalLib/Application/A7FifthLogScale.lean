module

public import NonLocalLib.Application.A7FifthFractional
public import NonLocalLib.Application.A7Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Logarithmic time scale in Theorem 5.1

Work in cycles for integration. The expansion and the diffusivity
in the statement use angular frequency.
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

def logExpansion (J : X → ℝ) (c : ℝ) :=
  Tendsto (fun η => (1 - (angular J η).re) / (‖η‖ ^ 2 * (-log ‖η‖)))
    (𝓝[≠] (0:X)) (𝓝 c)

def shape (r : ℝ) := (2*π*r)^2 * (-log (2*π*r))

def scale (t : ℝ) := √(t * log t)
def logHeat (c : ℝ) := coefficientInCycles 2 (c/2)

theorem scale_pos (ht : 1 < t) : 0 < scale t := by
  have ht' : 0 < t := zero_lt_one.trans ht
  exact Real.sqrt_pos_of_pos (mul_pos ht' (log_pos ht))

theorem scale_large : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem to_zero (ξ : X) :
    Tendsto (fun t => (scale t)⁻¹ • ξ) atTop (𝓝 0) := by
  simpa using scale_large.inv_tendsto_atTop.smul_const ξ

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem scaled_norm (ht : 1 < t) (ξ : X) : ‖(scale t)⁻¹ • ξ‖ = ‖ξ‖ / scale t := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (scale_pos ht)).le,div_eq_inv_mul]

variable {c : ℝ}

theorem logExpansion.cycles (g : logExpansion J c) :
    Tendsto (fun ξ => loss J ξ / shape ‖ξ‖) (𝓝[≠] (0:X)) (𝓝 c) := by
  have hp : 0 < 2 * π := by positivity
  have hz : Tendsto (fun x : X => (2*π) • x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Tendsto (fun x : X => (2*π) • x) (𝓝[≠] 0) (𝓝 ((2*π) • (0:X))) :=
        (show Continuous (fun x : X => (2*π) • x) by fun_prop).continuousWithinAt
      rwa [smul_zero] at hc
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact smul_ne_zero hp.ne' (show x ≠ 0 from hx)
  unfold logExpansion at g
  simpa only [Function.comp_def,angular_at,norm_smul,Real.norm_of_nonneg hp.le,loss,shape]
    using g.comp hz

#print axioms logExpansion.cycles

end NonLocalLib.Application.A7.Fifth
