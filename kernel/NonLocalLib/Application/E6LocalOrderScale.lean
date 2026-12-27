module

public import NonLocalLib.Application.E6LocalOrderCompact
public import NonLocalLib.Application.F7RoundTwoFourier
public import NonLocalLib.Application.F7RoundTwoEndpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Match the phase and the two normalizations before taking the endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem weight_eq (σ : ℝ) (z : E) :
    radial (exponent E σ) z = Fractional.weight (2 * (σ / 2)) z := by
  unfold radial exponent Fractional.weight
  congr 1
  ring

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem two_gaps (z ξ : E) :
    phase z ξ = 2 * Symbol.gap ⟪(2*π) • ξ,z⟫ := by
  rw [← F7.phaseGap,phase,Fractional.phase,Real.fourierChar_apply,
    inner_neg_right, real_inner_smul_left,real_inner_comm z ξ,neg_neg]

omit [Nontrivial E] in
theorem two_symbols (σ : ℝ) (ξ : E) :
    symbol σ ξ = 2 * Fractional.symbol (σ / 2) ((2*π) • ξ) := by
  rw [symbol, Fractional.symbol, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [weight_eq, two_gaps, Fractional.density]
  ring

theorem coefficient_eq (hs : σ ∈ Ioo (0:ℝ) 2) :
    coefficient E σ = (2 * Fractional.symbol (σ/2) (unitVector E))⁻¹ := by
  have ht : 0 < σ / 2 := half_pos hs.1
  have hx : 0 < 2 * π := by positivity
  rw [coefficient,two_symbols,Fractional.symbol_eq ht (unit_norm E),norm_smul,
    unit_norm, mul_one,Real.norm_eq_abs,abs_of_pos hx,mul_div_cancel₀ _ two_ne_zero]
  have := Real.rpow_pos_of_pos hx σ
  rw [mul_left_comm (2:ℝ) ((2*π)^σ), ← div_div,div_self this.ne',one_div]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
