module

public import NonLocalLib.Kernel.FractionalInversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary angular Fourier coordinates for fractional powers

Both the direct and inverse integrals carry the same factor (2π)^(−n/2).
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Module
open scoped FourierTransform RealInnerProductSpace

namespace NonLocalLib.Kernel.Fractional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def angular (f : E → ℂ) (ξ : E) : ℂ :=
  ((2 * π) ^ (-(finrank ℝ E : ℝ) / 2)) • transform f ξ

def inverseAngular (g : E → ℂ) (x : E) : ℂ :=
  ((2 * π) ^ (-(finrank ℝ E : ℝ) / 2)) • ∫ ξ, phase (-x) ξ * g ξ

/-- A dilation of frequency space accounts for both normalization factors. -/
theorem angular_conversion (s : ℝ) (f : E → ℂ) :
    inverseAngular (fun ξ => (‖ξ‖ ^ (2*s) : ℝ) • angular f ξ) =
      𝓕⁻ (fun ξ => (‖(2 * π) • ξ‖ ^ (2*s) : ℝ) • 𝓕 f ξ) := by
  funext x
  let c := (2 * π) ^ (-(finrank ℝ E : ℝ) / 2)
  let g := fun ξ => phase (-x) ξ * ((‖ξ‖ ^ (2*s) : ℝ) • transform f ξ)
  have ha : 0 < 2 * π := by positivity
  have hc : c * c = ((2 * π) ^ finrank ℝ E)⁻¹ := by
    unfold c
    rw [← Real.rpow_add ha, show -(finrank ℝ E : ℝ) / 2 + -(finrank ℝ E : ℝ) / 2 =
      -(finrank ℝ E : ℝ) by ring, Real.rpow_neg ha.le, Real.rpow_natCast]
  have hx (ξ : E) : phase (-x) ξ * ((‖ξ‖ ^ (2*s) : ℝ) • angular f ξ) = c • g ξ := by
    unfold angular g c
    rw [smul_comm (‖ξ‖ ^ (2*s) : ℝ), mul_smul_comm]
  rw [inverseAngular, Real.fourierInv_eq']
  simp_rw [hx]
  rw [integral_smul, smul_smul, hc, ← Measure.integral_comp_smul_of_nonneg volume g
    (2 * π) (hR := ha.le)]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold g
  rw [phase, real_inner_smul_right, inner_neg_left, real_inner_comm ξ x, transform_cycles,
    smul_eq_mul]
  simp

/-- Both Fourier directions in the same normalization and angular variables. -/
theorem angular_multiplier [Nontrivial E] {s : ℝ} {e : E} (hs : 0 < s) (hs' : s < 1)
    (he : ‖e‖ = 1) (f : SchwartzMap E ℂ) :
    angular (laplace s e f) = (fun ξ => (‖ξ‖ ^ (2*s) : ℝ) • angular f ξ) ∧
      laplace s e f = inverseAngular (fun ξ => (‖ξ‖ ^ (2*s) : ℝ) • angular f ξ) := by
  constructor
  · funext ξ
    rw [angular, multiplier hs hs' he f.integrable (schwartz_integrable hs hs' f), angular]
    exact smul_comm _ _ _
  · rw [angular_conversion, inverse_multiplier hs hs' he f]

end NonLocalLib.Kernel.Fractional
