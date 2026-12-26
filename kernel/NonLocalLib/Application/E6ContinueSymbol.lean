module

public import NonLocalLib.Application.E6ContinueStrong
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The symbol of the unnormalized difference form

Mathlib uses frequencies in cycles, with phases exp(2 π i t).
We determine the normalization from the angular-frequency symbol
of (1.2), without assuming the integral representation (1.3).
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

def phase (z ξ : E) : ℝ := ‖(fourierChar ⟪z,ξ⟫ : ℂ) - 1‖ ^ 2

def symbol (σ : ℝ) (ξ : E) : ℝ :=
  ∫ z, radial (exponent E σ) z * phase z ξ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem phase_cont : Continuous (fun r : E × E => phase r.1 r.2) := by
  have ht : Continuous (fun r : E × E => ⟪r.1,r.2⟫) := continuous_fst.inner continuous_snd
  exact (((continuous_subtypeVal.comp (continuous_fourierChar.comp ht)).sub
    continuous_const).norm.pow 2)

theorem isotropic (σ : ℝ) : Function.IsRadial (symbol (E := E) σ) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro T
  funext ξ
  have h := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun z => radial (exponent E σ) z * phase z (T ξ))
  change symbol σ (T ξ) = symbol σ ξ
  unfold symbol
  rw [← h]
  simp only [radial,phase,T.norm_map,T.inner_map_map]

theorem scaling (σ : ℝ) (hr : 0 < r) (ξ : E) :
    symbol σ (r • ξ) = r ^ σ * symbol σ ξ := by
  let d := exponent E σ
  let F := fun z : E => radial d z * phase z (r • ξ)
  have h (z : E) : F (r⁻¹ • z) = r ^ d * (radial d z * phase z ξ) := by
    have hp : phase (r⁻¹ • z) (r • ξ) = phase z ξ := by
      rw [phase,phase,real_inner_smul_left,real_inner_smul_right,inv_mul_cancel_left₀ hr.ne']
    unfold F radial
    rw [hp,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _),Real.inv_rpow hr.le,
      Real.rpow_neg hr.le,inv_inv,mul_assoc]
  have he := Measure.integral_comp_inv_smul_of_nonneg volume F hr.le
  simp_rw [h] at he
  rw [integral_const_mul,smul_eq_mul,← Real.rpow_natCast] at he
  change r ^ d * symbol σ ξ =
    r ^ (finrank ℝ E:ℝ) * symbol σ (r • ξ) at he
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hr (finrank ℝ E:ℝ)).ne'
  rw [← he,← mul_assoc,← Real.rpow_add hr]
  rfl

theorem symbol_at (hσ : 0 < σ) {e : E} (he : ‖e‖ = 1) (ξ : E) :
    symbol σ ξ = ‖ξ‖ ^ σ * symbol σ e := by
  by_cases h : ξ = 0
  · subst ξ
    simp [symbol,phase,Real.zero_rpow hσ.ne']
  have heq : ‖ξ‖ = ‖‖ξ‖ • e‖ := by simp [norm_smul,he]
  exact (isotropic σ heq).trans (scaling σ (norm_pos_iff.mpr h) e)

theorem exists_unit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  refine ⟨‖x‖⁻¹ • x,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def unitVector (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : E := Classical.choose (exists_unit E)

theorem unit_norm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ‖unitVector E‖ = 1 := Classical.choose_spec (exists_unit E)

end Spectral

end NonLocalLib.Application.E6Continue
