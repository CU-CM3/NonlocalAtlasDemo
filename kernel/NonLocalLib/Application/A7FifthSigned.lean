module

public import NonLocalLib.Application.A7FifthFractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Profile for general signed data

Scale the comparison heat flow before passing to the limit. At zero
frequency one recovers the integral of the datum with its sign.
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

def multiplier (a A : ℝ) (ξ : X) : ℂ := exp (-(A * ‖ξ‖ ^ a))

def scaledHeat (a A : ℝ) (u : State X) (t : ℝ) (ξ : X) :=
  multiplier a A ξ * wave u ((zoom a t)⁻¹ • ξ)

theorem wave_continuous (u : State X) : Continuous (wave u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (embed_integrable (L1.integrable_coeFn u))

theorem mass_at_zero (u : State X) : wave u 0 = Complex.ofReal (∫ x, u x) := by
  rw [wave,Real.fourier_eq,← integral_complex_ofReal]
  simp [complexify]

theorem positive_mass {u : State X} (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    wave u 0 = (‖u‖ : ℂ) := by
  rw [mass_at_zero,L1.norm_eq_integral_norm]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [Real.norm_of_nonneg hx]

theorem zoom_heat (ha : 0 < a) (A : ℝ) (u : State X) (ht : 0 < t) (x : X) :
    t ^ ((finrank ℝ X:ℝ) / a) • density (heat a A) (wave u) t (zoom a t • x) =
      𝓕⁻ (scaledHeat a A u t) x := by
  have hp : (zoom a t) ^ finrank ℝ X = t ^ ((finrank ℝ X : ℝ) / a) := by
    rw [zoom,← Real.rpow_mul_natCast ht.le]
    congr 1
    ring
  rw [← hp,density,Real.fourierInv_eq,Real.fourierInv_eq,
    ← Measure.integral_comp_inv_smul_of_nonneg volume _ (zoom_pos a ht).le]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ (zoom_pos a ht).ne',
    profile,heat,mul_assoc A,zoom_power ha ht,scaledHeat,multiplier]

#print axioms positive_mass
#print axioms zoom_heat

end NonLocalLib.Application.A7.Fifth
