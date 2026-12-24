module

public import NonLocalLib.Kernel.RadialTransform
public import NonLocalLib.Kernel.RadialSobolev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compatibility with the physical integral on Schwartz inputs

The weighted multiplier and the spatial edge integral coincide almost
everywhere. Identification uses Fourier duality against compactly supported
smooth tests, avoiding an extra Fourier inversion integrability assumption.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Real
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e : E}

def testData (t : ℝ) (f : 𝓢(E, ℂ)) : Data E :=
  (SchwartzMap.smulLeftCLM ℂ (fun ξ : E => (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ))
    (𝓕 f)).toLp 2

theorem realize_testData (t : ℝ) (f : 𝓢(E, ℂ)) :
    realize t (testData t f) = (f : 𝓢'(E, ℂ)) := by
  rw [realize, besselPotential_neg_apply_eq_iff, Lp.fourierInv_toTemperedDistribution_eq,
    testData, SchwartzMap.toLp_fourierInv_eq, Lp.toTemperedDistribution_toLp_eq,
    besselPotential, fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop),
    SchwartzMap.fourierMultiplierCLM_apply]

theorem testData_ae (t : ℝ) (f : 𝓢(E, ℂ)) :
    ⇑(testData t f) =ᵐ[volume]
      fun ξ => ((weight ξ ^ t : ℝ) : ℂ) * 𝓕 (f : E → ℂ) ξ := by
  unfold testData
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ
    (fun ξ : E => (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) (𝓕 f)).coeFn_toLp
      (p := 2) two_ne_zero volume] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), weight, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), smul_eq_mul, show (1 / 2 : ℝ) * t = t / 2 by ring]
  rfl

/-- An integrable function whose Fourier transform is the L² class g is
represented by the inverse L² transform of g. -/
theorem inverse_ae {f : E → ℂ} (hf : Integrable f) {g : Data E}
    (hh : ⇑g =ᵐ[volume] 𝓕 f) :
    ⇑(𝓕⁻ g : Data E) =ᵐ[volume] f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ g : Data E)).locallyIntegrable (by norm_num)) hf.locallyIntegrable
  intro q hq hqc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ q) := hqc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ q) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  have hswap : (∫ x, 𝓕 (𝓕⁻ φ) x • f x) = ∫ ξ, 𝓕⁻ φ ξ • 𝓕 f ξ := by
    simpa [-fourier_fourierInv_eq] using!
      VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      (μ := volume) (ν := volume) continuous_fourierChar continuous_inner
      (𝓕⁻ φ).integrable hf
  calc
    _ = ((𝓕⁻ g : Data E) : 𝓢'(E, ℂ)) φ := by simp [φ]
    _ = ∫ ξ, 𝓕⁻ φ ξ • g ξ := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ ξ, 𝓕⁻ φ ξ • 𝓕 f ξ := by
      apply integral_congr_ae
      filter_upwards [hh] with ξ hξ
      rw [hξ]
    _ = ∫ x, q x • f x := by rw [← hswap, fourier_fourierInv_eq]; simp [φ]

theorem component_test_transform (hk : Isotropic.Profile E k) (he : ‖e‖ = 1) (f : 𝓢(E, ℂ)) :
    ⇑(component k e (testData 1 f)) =ᵐ[volume] 𝓕 (derivative k e f) := by
  unfold component
  filter_upwards [(nonlocal_bound hk he).apply_ae (testData 1 f),
    testData_ae 1 f] with ξ hm hf
  rw [hm, hf, chart, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul,
    ← Fractional.transform_cycles, ← Fractional.transform_cycles,
    transform_derivative hk he]
  rfl

/-- The normalized order-one multiplier corresponds to the actual integral
for every Schwartz input. -/
theorem component_test (hk : Isotropic.Profile E k) (he : ‖e‖ = 1) (f : 𝓢(E, ℂ)) :
    ⇑(𝓕⁻ (component k e (testData 1 f)) : Data E) =ᵐ[volume] derivative k e f :=
  inverse_ae (show Integrable (derivative k e f) volume from
    (edge_integrable hk he f).integral_prod_right) (component_test_transform hk he f)

end NonLocalLib.Kernel.RadialDerivative
