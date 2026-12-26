module

public import NonLocalLib.Application.E6ContinueSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Strict positivity of the Fourier calibration

The phase costs O(‖z‖²) at the origin and is bounded at infinity.
It is strictly positive on a neighborhood of half a unit vector.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem phase_bound {e : E} (he : ‖e‖ = 1) (z : E) :
    phase z e ≤ (2 * π + 2)^2 * (min ‖z‖ 1)^2 := by
  rw [phase,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases le_total ‖z‖ 1 with h|h
  · rw [min_eq_left h,Real.fourierChar_apply,mul_comm _ Complex.I]
    refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2 * π)]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z e)
      (by positivity : 0 ≤ 2 * π)).trans ?_
    rw [he,mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (norm_nonneg _)
  · rw [min_eq_right h,mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe,norm_one]
    linarith [pi_pos]

theorem symbol_int [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) {e : E} (he : ‖e‖ = 1) :
    Integrable (fun z => radial (exponent E σ) z * phase z e) := by
  have hi := gain_int (volume : Measure E)
    (show (finrank ℝ E:ℝ) < exponent E σ from lt_add_of_pos_right _ hσ.1)
    (show exponent E σ < (finrank ℝ E:ℝ)+2 from add_lt_add_right hσ.2 _)
  have hp : Continuous (fun z : E => phase z e) :=
    phase_cont.comp (continuous_id.prodMk continuous_const)
  refine (hi.const_mul ((2 * π + 2)^2)).mono'
    ((measurable_norm.pow_const _).mul hp.measurable).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  have hr : 0 ≤ radial (exponent E σ) z := Real.rpow_nonneg (norm_nonneg _) _
  have h : 0 ≤ phase z e := sq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr h),gain,Real.rpow_two,
    mul_left_comm ((2 * π + 2)^2)]
  exact mul_le_mul_of_nonneg_left (phase_bound he z) hr

theorem symbol_pos [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) {e : E} (he : ‖e‖ = 1) :
    0 < symbol σ e := by
  let x := (1/2:ℝ) • e
  have hx : 0 < ‖x‖ := by simp [x,norm_smul,he]
  have hp : 0 < phase x e := by
    rw [phase,Real.fourierChar_apply,show 2 * π * ⟪x,e⟫ = π by
      rw [show x = (1/2:ℝ) • e by rfl,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
      ring,Complex.exp_pi_mul_I]
    exact pow_pos (norm_pos_iff.mpr (by norm_num)) _
  have hct : ContinuousAt (fun z : E => radial (exponent E σ) z * phase z e) x :=
    (continuous_norm.continuousAt.rpow_const (Or.inl hx.ne')).mul
      (phase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have h0 : 0 ≤ fun z : E => radial (exponent E σ) z * phase z e :=
    fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  apply (integral_pos_iff_support_of_nonneg h0 (symbol_int hσ he)).mpr
  exact Measure.measure_pos_of_mem_nhds volume
    (hct.eventually_ne (mul_pos (Real.rpow_pos_of_pos hx _) hp).ne')

/-- The constant for *both* orientations of a bond, determined directly
from the symbol (1.2). The phase factors use Mathlib's 2π convention. -/
def coefficient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] (σ : ℝ) := (2 * π)^σ / symbol σ (unitVector E)

theorem coefficient_pos [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) :
    0 < coefficient E σ :=
  div_pos (Real.rpow_pos_of_pos (by positivity) _) (symbol_pos hσ (unit_norm E))

theorem calibrated [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (ξ : E) :
    coefficient E σ * symbol σ ξ = (2 * π * ‖ξ‖)^σ := by
  rw [coefficient,symbol_at hσ.1 (unit_norm E) ξ,
    Real.mul_rpow (by positivity : 0 ≤ 2 * π) (norm_nonneg _)]
  have hp := (symbol_pos hσ (unit_norm E)).ne'
  field_simp

end Spectral

end NonLocalLib.Application.E6Continue
