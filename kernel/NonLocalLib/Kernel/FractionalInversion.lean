module

public import NonLocalLib.Kernel.FractionalFourier
public import NonLocalLib.Kernel.FractionalPointwise
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fourier inversion of the fractional multiplier

Mathlib uses cycles per unit length. The multiplier in this convention is
the norm of 2πξ raised to 2s. In angular variables the multiplier is ‖ξ‖^(2s).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped FourierTransform

namespace NonLocalLib.Kernel.Fractional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ}

/-- An integrable majorant uses the zeroth and second moments of a Schwartz function. -/
theorem multiplier_integrable (hs : 0 < s) (hs' : s < 1) (f : SchwartzMap E ℂ) :
    Integrable (fun ξ => (‖(2 * π) • ξ‖ ^ (2*s) : ℝ) • f ξ) := by
  let c := ‖2 * π‖ ^ (2*s)
  have hc : 0 ≤ c := Real.rpow_nonneg (norm_nonneg _) _
  have h0 : Integrable (fun ξ => ‖f ξ‖) := f.integrable.norm
  have h2 := SchwartzMap.integrable_pow_mul volume f 2
  have hh : Continuous (fun ξ => (‖(2 * π) • ξ‖ ^ (2*s) : ℝ) • f ξ) := by
    have hf := f.continuous
    have hp : 0 ≤ 2*s := by positivity
    fun_prop
  apply ((h0.add h2).const_mul c).mono' hh.aestronglyMeasurable
  filter_upwards with ξ
  have hb : ‖ξ‖ ^ (2*s) ≤ 1 + ‖ξ‖ ^ 2 := by
    rcases le_total ‖ξ‖ 1 with h | h
    · exact (Real.rpow_le_one (norm_nonneg _) h (by positivity : 0 ≤ 2*s)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : 2*s ≤ 2)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_smul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Pi.add_apply, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  simpa [add_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg (f ξ))

variable [Nontrivial E] {e : E}

/-- The cycles-per-length multiplier follows from the angular transform by substitution. -/
theorem fourier_laplace (hs : 0 < s) (hs' : s < 1) (he : ‖e‖ = 1)
    (f : SchwartzMap E ℂ) :
    𝓕 (laplace s e f) = fun ξ => (‖(2 * π) • ξ‖ ^ (2*s) : ℝ) • 𝓕 (f : E → ℂ) ξ := by
  funext ξ
  rw [← transform_cycles, ← transform_cycles]
  exact multiplier hs hs' he f.integrable (schwartz_integrable hs hs' f) _

/-- Pointwise Fourier inversion, using both continuity and absolute convergence. -/
theorem inverse_multiplier (hs : 0 < s) (hs' : s < 1) (he : ‖e‖ = 1)
    (f : SchwartzMap E ℂ) :
    𝓕⁻ (fun ξ => (‖(2 * π) • ξ‖ ^ (2*s) : ℝ) • 𝓕 (f : E → ℂ) ξ) = laplace s e f := by
  rw [← fourier_laplace hs hs' he f]
  apply (laplace_continuous hs hs' e f).fourierInv_fourier_eq
    (laplace_integrable e (schwartz_integrable hs hs' f))
  rw [fourier_laplace hs hs' he f]
  exact multiplier_integrable hs hs' (𝓕 f)

end NonLocalLib.Kernel.Fractional
