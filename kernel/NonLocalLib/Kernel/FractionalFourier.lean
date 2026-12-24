module

public import NonLocalLib.Kernel.FractionalLaplace
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Whole-space Fourier multiplier for the centered singular integral

Negative angular phase exp(−i⟪ξ,x⟫). The frequency conversion to Mathlib
also records the factor of 2π required for cycles per unit length.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Function Real
open scoped RealInnerProductSpace FourierTransform

namespace NonLocalLib.Kernel.Fractional

open Increment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unit-modulus character in angular frequency variables. -/
def phase (ξ x : E) : ℂ := Complex.exp (((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I)

/-- Fourier integral before applying the dimension-dependent scalar. -/
def transform (f : E → ℂ) (ξ : E) : ℂ := ∫ x, phase ξ x * f x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_phase (ξ x : E) : ‖phase ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_phase (ξ : E) : Continuous (phase ξ) := by
  unfold phase
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_add (ξ x z : E) : phase ξ (x + z) = phase ξ x * phase ξ z := by
  simp only [phase, inner_add_right, neg_add, Complex.ofReal_add, add_mul, Complex.exp_add]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_product (ξ z : E) :
    (phase ξ z - 1) * (phase ξ (-z) - 1) = 2 * (Symbol.gap ⟪ξ, z⟫ : ℂ) := by
  have h : phase ξ z * phase ξ (-z) = 1 := by
    rw [← phase_add]
    simp [phase]
  have h' : phase ξ z + phase ξ (-z) = 2 * (Real.cos ⟪ξ, z⟫ : ℂ) := by
    simp only [phase, inner_neg_right, neg_neg, Complex.ofReal_neg, Complex.ofReal_cos,
      Complex.cos, neg_mul]
    ring
  rw [Symbol.gap, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination h - h'

variable {f : E → ℂ}

theorem phase_integrable (hf : Integrable f) (ξ : E) :
    Integrable (fun x => phase ξ x * f x) := by
  apply hf.norm.mono' ((continuous_phase ξ).aestronglyMeasurable.mul hf.1)
  filter_upwards with x
  simp [norm_phase]

theorem transform_diff (hf : Integrable f) (z ξ : E) :
    transform (diff f z) ξ = (phase ξ (-z) - 1) * transform f ξ := by
  have hi : Integrable (fun x => f (x + z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hf
  unfold transform diff
  simp_rw [mul_sub]
  rw [integral_sub (phase_integrable hi ξ) (phase_integrable hf ξ), sub_mul, one_mul]
  congr 1
  rw [← integral_add_right_eq_self (fun x => phase ξ x * f x) z, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← phase_add]
  simp [add_comm]

theorem transform_second (hf : Integrable f) (z ξ : E) :
    transform (second f z) ξ = 2 * (Symbol.gap ⟪ξ, z⟫ : ℂ) * transform f ξ := by
  rw [second, transform_diff (integrable_diff hf z), neg_neg, transform_diff hf, ← mul_assoc,
    phase_product]

theorem transform_const_mul (c : ℂ) (f : E → ℂ) (ξ : E) :
    transform (fun x => c * f x) ξ = c * transform f ξ := by
  unfold transform
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

/-- Fourier exchange for any integrable kernel, with no separate convergence
of the uncancelled pieces required. -/
theorem transform_exchange {K : E → E → ℂ}
    (h : Integrable (uncurry K) (volume.prod volume)) (ξ : E) :
    transform (fun x => ∫ z, K z x) ξ = ∫ z, transform (K z) ξ := by
  have hφ : AEStronglyMeasurable (fun p : E × E => phase ξ p.2) (volume.prod volume) :=
    ((continuous_phase ξ).comp continuous_snd).aestronglyMeasurable
  have hj : Integrable (uncurry (fun z x => phase ξ x * K z x)) (volume.prod volume) := by
    apply h.norm.mono' (hφ.mul h.1)
    filter_upwards with p
    simp [norm_phase]
  unfold transform
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap hj).symm

/-- The unnormalized symbol is valid even for zero frequency. -/
theorem transform_centered {s : ℝ} (hf : Integrable f)
    (h : Integrable (uncurry (centered s f)) (volume.prod volume)) (ξ : E) :
    transform (fun x => ∫ z, centered s f z x) ξ =
      (2 * (symbol s ξ : ℂ)) * transform f ξ := by
  rw [transform_exchange h]
  have heq (z : E) : transform (centered s f z) ξ =
      density s ξ z • (2 * transform f ξ) := by
    unfold centered
    rw [transform_const_mul, transform_second hf, density, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  simp_rw [heq]
  rw [integral_smul_const, Complex.real_smul, symbol]
  ring

/-- Identify the angular convention with Mathlib at cycles per unit length. -/
theorem transform_cycles (f : E → ℂ) (ξ : E) :
    transform f ((2 * π) • ξ) = 𝓕 f ξ := by
  rw [transform, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [phase, real_inner_smul_left, real_inner_comm x ξ, smul_eq_mul]
  simp only [neg_mul]

/-- The exact multiplier on any integrable input with integrable centered density.
The symbol in the normalization denominator is proved positive. -/
theorem multiplier [Nontrivial E] {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {e : E} (he : ‖e‖ = 1) (hf : Integrable f)
    (h : Integrable (uncurry (centered s f)) (volume.prod volume)) (ξ : E) :
    transform (laplace s e f) ξ = (‖ξ‖ ^ (2*s) : ℝ) • transform f ξ := by
  have h0 : (symbol s e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (symbol_unit_pos hs hs' he).ne'
  unfold laplace
  rw [transform_const_mul, transform_centered hf h, symbol_eq hs he ξ, Complex.real_smul,
    Complex.ofReal_mul]
  field_simp

end NonLocalLib.Kernel.Fractional
