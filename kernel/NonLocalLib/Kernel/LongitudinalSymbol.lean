module

public import NonLocalLib.Kernel.RadialTranslation
public import NonLocalLib.Kernel.FourthMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The projected translation difference at a single frequency

The square of a chord on the unit circle equals its tangent square
times a sinc factor. The latter is continuous even at orthogonality.
The two Sobolev weights are included in the square.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Longitudinal

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Module Real FourierTransform NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Kernel.L2Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e g : E}

def freq (ξ : E) : E := (2 * π / weight ξ) • ξ

def cutoffFactor (ξ z : E) := sinc (⟪(2 * π) • ξ,z⟫ / 2) ^ 2

def coefficient (k : ℝ → ℝ) (e g z : E) :=
  k ‖z‖ / ‖z‖ ^ 2 * (⟪e,z⟫ * ⟪g,z⟫)

def summand (k : ℝ → ℝ) (e g z ξ : E) :=
  coefficient k e g z * ‖stepSymbol z ξ‖ ^ 2

def symbol (k : ℝ → ℝ) (e g ξ : E) : ℝ := ∫ z, summand k e g z ξ

def principal (e g ξ : E) : ℝ :=
  (⟪e,g⟫ * ‖freq ξ‖ ^ 2 + 2 * (⟪e,freq ξ⟫ * ⟪g,freq ξ⟫)) /
    (finrank ℝ E + 2 : ℝ)

private theorem sinc_chord (x : ℝ) : 2 * sin (x / 2) = x * sinc (x / 2) := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem chord (ξ z : E) :
    ‖stepSymbol z ξ‖ ^ 2 = ⟪freq ξ,z⟫ ^ 2 * cutoffFactor ξ z := by
  rw [stepSymbol,norm_div,Complex.norm_real,Real.norm_of_nonneg (weight_pos ξ).le,
    Fractional.phase,inner_neg_right,neg_neg,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,sinc_chord,div_pow,Real.norm_eq_abs,sq_abs,
    freq,cutoffFactor]
  simp only [real_inner_smul_left]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem factorization (k : ℝ → ℝ) (e g z ξ : E) :
    summand k e g z ξ = four k e g (freq ξ) (freq ξ) z * cutoffFactor ξ z := by
  rw [summand,chord,coefficient,four]
  ring

theorem coefficient_bound (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (z : E) : |coefficient k e g z| ≤ k ‖z‖ := by
  have hp := hk.nonneg _ (norm_nonneg z)
  by_cases hz : z = 0
  · simpa [hz,coefficient] using hp
  have h₁ : |⟪e,z⟫| ≤ ‖z‖ := by simpa [he] using abs_real_inner_le_norm e z
  have h₂ : |⟪g,z⟫| ≤ ‖z‖ := by simpa [hg] using abs_real_inner_le_norm g z
  rw [coefficient,abs_mul,abs_of_nonneg (by positivity : 0 ≤ k ‖z‖ / ‖z‖^2),abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _))
    (by positivity : 0 ≤ k ‖z‖ / ‖z‖^2)).trans_eq ?_
  rw [← sq,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

theorem summand_bound (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (z ξ : E) : ‖summand k e g z ξ‖ ≤ k ‖z‖ * ‖z‖ ^ 2 * (2*π)^2 := by
  rw [summand,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖stepSymbol z ξ‖)]
  refine (mul_le_mul (coefficient_bound hk he hg z)
    (pow_le_pow_left₀ (norm_nonneg _) (stepSymbol_small z ξ) 2) (sq_nonneg _)
    (hk.nonneg _ (norm_nonneg _))).trans_eq ?_
  ring

theorem joint (hk : Measurable k) (e g : E) :
    Measurable (fun p : E × E => summand k e g p.1 p.2) := by
  unfold summand coefficient stepSymbol Fractional.phase weight
  fun_prop

theorem summand_integrable (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (ξ : E) : Integrable (fun z => summand k e g z ξ) := by
  refine (hk.finite.mul_const ((2*π)^2)).mono' ?_
    (ae_of_all _ fun z => summand_bound hk he hg z ξ)
  exact ((joint hk.measurable e g).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

end NonLocalLib.Kernel.Longitudinal
