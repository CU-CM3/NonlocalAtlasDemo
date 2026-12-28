module

public import NonLocalLib.Application.A7FifthUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Frequency convention

For angular frequency η the corresponding frequency in cycles is
η/(2π). Both the expansion at zero and the initial transform are
converted, so that the coefficient in the limiting PDE is unchanged.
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

def angularExpansion (J : X → ℝ) (a A : ℝ) :=
  Tendsto (fun η => (1 - (angular J η).re) / ‖η‖ ^ a) (𝓝[≠] (0:X)) (𝓝 A)

def coefficientInCycles (a A : ℝ) := A * (2*π)^a

theorem angular_at (f : X → ℝ) (ξ : X) :
    angular f ((2*π) • ξ) = 𝓕 (complexify f) ξ := by
  rw [angular,inv_smul_smul₀ (by positivity : 2*π ≠ 0)]

theorem angularExpansion.cycles (g : angularExpansion J a A) :
    Expansion J a (coefficientInCycles a A) := by
  have hp : 0 < 2 * π := by positivity
  have hz : Tendsto (fun x : X => (2*π) • x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Tendsto (fun x : X => (2*π) • x) (𝓝[≠] 0) (𝓝 ((2*π) • (0:X))) :=
        (show Continuous (fun x : X => (2*π) • x) by fun_prop).continuousWithinAt
      rwa [smul_zero] at hc
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact smul_ne_zero hp.ne' (show x ≠ 0 from hx)
  unfold angularExpansion at g
  apply ((g.comp hz).mul_const ((2*π)^a)).congr'
  filter_upwards with ξ
  simp only [Function.comp_apply,angular_at,norm_smul,Real.norm_of_nonneg hp.le,
    Real.mul_rpow hp.le (norm_nonneg ξ),loss]
  rw [mul_comm ((2*π)^a),← div_div,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne']

theorem integrable_cycles {u : State X} (hu : Integrable (angular (⇑u))) :
    Integrable (wave u) :=
  (integrable_comp_smul_iff volume (wave u)
    (inv_ne_zero (by positivity : 2*π ≠ 0))).mp hu

theorem heat_angular (f : State X) (a A t : ℝ) (η : X) :
    profile (heat a (coefficientInCycles a A)) (wave f) t ((2*π)⁻¹ • η) =
      (exp (-(A * ‖η‖ ^ a * t)) : ℂ) * angular (⇑f) η := by
  have hp : 0 < 2 * π := by positivity
  rw [profile,heat,coefficientInCycles,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    Real.mul_rpow (inv_pos.mpr hp).le (norm_nonneg _),Real.inv_rpow hp.le,
    ← mul_assoc (A * (2*π)^a),mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hp _).ne']
  rfl

#print axioms angularExpansion.cycles
#print axioms heat_angular

end NonLocalLib.Application.A7.Fifth
