module

public import NonLocalLib.Kernel.RadialRealization
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Pairing opposite Sobolev orders on Schwartz functions

Mathlib uses complex-linear distributions. The Hermitian pairing with a
test function therefore evaluates the distribution on the conjugate test.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ComplexConjugate

namespace NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def conjugateTest (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  φ.postcompCLM Complex.conjCLE.toContinuousLinearMap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conjugateTest_apply (φ : 𝓢(E, ℂ)) (x : E) :
    conjugateTest φ x = conj (φ x) := rfl

theorem inverse_conjugate (φ : 𝓢(E, ℂ)) (ξ : E) :
    𝓕⁻ (conjugateTest φ) ξ = conj (𝓕 φ ξ) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
    Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, smul_eq_mul, conjugateTest_apply, map_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- Weighted L² duality agrees with distribution evaluation at every order. -/
theorem realize_neg_eval (t : ℝ) (w : Data E) (φ : 𝓢(E, ℂ)) :
    realize (-t) w (conjugateTest φ) = inner ℂ (testData t φ) w := by
  have h := congrArg (fun T : 𝓢'(E, ℂ) => 𝓕⁻ T) (realize_fourier (-t) w)
  simp only [fourierInv_fourier_eq, neg_neg] at h
  rw [h, TemperedDistribution.fourierInv_apply, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, L2.inner_def]
  apply integral_congr_ae
  unfold testData
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ
    (fun ξ : E => (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) (𝓕 φ)).coeFn_toLp
      (p := 2) two_ne_zero volume] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), inverse_conjugate, RCLike.inner_apply]
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

end NonLocalLib.Kernel.RadialDerivative
