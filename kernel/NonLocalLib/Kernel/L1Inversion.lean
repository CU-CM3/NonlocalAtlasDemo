module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.FunProp

/-!
# The continuous version supplied by an integrable transform

Test the inverse transform against a compactly supported smooth real
function. The two Fourier exchanges involve only integrable functions.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform Real
open scoped ContDiff SchwartzMap
namespace NonLocalLib.Kernel.L1Inversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f : E → ℂ}

theorem inverse_continuous (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf.comp_neg

theorem representative (hf : Integrable f) (hg : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    (inverse_continuous hg).locallyIntegrable hf.locallyIntegrable
  intro q hq hqc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ q) := hqc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ q) := by fun_prop
  let φ := hc.toSchwartzMap hd
  have h₁ : (∫ x, 𝓕 (𝓕⁻ φ) x • f x) = ∫ ξ, 𝓕⁻ φ ξ • 𝓕 f ξ := by
    simpa [-fourier_fourierInv_eq] using!
      VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      (μ := volume) (ν := volume) continuous_fourierChar continuous_inner
      (𝓕⁻ φ).integrable hf
  have h₂ : (∫ ξ, 𝓕⁻ φ ξ • 𝓕 f ξ) = ∫ x, φ x • 𝓕⁻ (𝓕 f) x := by
    have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E)
      (μ := volume) (ν := volume) continuous_fourierChar (continuous_inner.neg)
      φ.integrable hg
    have hl : (-innerₗ E).flip = -innerₗ E := by
      ext u v
      exact congrArg Neg.neg (real_inner_comm _ _)
    rw [hl] at he
    simp_rw [SchwartzMap.fourierInv_coe]
    exact he
  rw [fourier_fourierInv_eq] at h₁
  simpa [φ] using (h₁.trans h₂).symm

#print axioms representative

end NonLocalLib.Kernel.L1Inversion
