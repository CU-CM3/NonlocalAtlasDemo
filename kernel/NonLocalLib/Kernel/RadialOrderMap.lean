module

public import NonLocalLib.Kernel.RadialRealization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# One derivative across the Fourier Sobolev scale

Every allowed order gives the same physical operator on test functions.
This compatibility follows from the Bessel weights and is established
without differentiating the symbol.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Real
open scoped SchwartzMap

namespace NonLocalLib.Kernel.RadialDerivative

open L2Multiplier Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e : E} {s : ℝ}

/-- Explicit cost of lowering regularity by s. -/
def cost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ z : E, moment k s z) * (2 * π) ^ s

/-- A bounded complex linear map between weighted Fourier charts. -/
def orderMap (k : ℝ → ℝ) (e : E) (s : ℝ) : Data E →L[ℂ] Data E :=
  op volume (cost E k s) (multiplier s (cycles k e))

theorem orderMap_norm (hk : Profile E k) (he : ‖e‖ = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := E) k s)) :
    ‖orderMap k e s‖ ≤ cost E k s :=
  (order_multiplier hk.measurable hk.nonneg he hs hs' hm).op_norm volume

theorem orderMap_test (hk : Profile E k) (he : ‖e‖ = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := E) k s))
    (t : ℝ) (f : 𝓢(E, ℂ)) :
    ⇑(orderMap k e s (testData t f)) =ᵐ[volume] fun ξ =>
      ((weight ξ ^ (t - s) : ℝ) : ℂ) * 𝓕 (derivative k e f) ξ := by
  have hb := order_multiplier hk.measurable hk.nonneg he hs hs' hm
  unfold orderMap cost
  filter_upwards [hb.apply_ae (testData t f), testData_ae t f] with ξ hξ hf
  rw [hξ, hf, chart, ← Fractional.transform_cycles, ← Fractional.transform_cycles,
    transform_derivative hk he]
  rfl

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem undo_weight (r : ℝ) (ξ : E) :
    ((1 + ‖ξ‖ ^ 2) ^ (-r / 2) : ℝ) * weight ξ ^ r = 1 := by
  rw [weight, sqrt_eq_rpow, ← rpow_mul (by positivity), ← rpow_add (by positivity),
    show -r / 2 + (1 / 2 : ℝ) * r = 0 by ring, rpow_zero]

theorem orderMap_realize (hk : Profile E k) (he : ‖e‖ = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := E) k s))
    (t : ℝ) (f : 𝓢(E, ℂ)) :
    realize (t - s) (orderMap k e s (testData t f)) =
      realize 0 (component k e (testData 1 f)) := by
  let u := component k e (testData 1 f)
  have hu : ⇑u =ᵐ[volume] 𝓕 (derivative k e f) := component_test_transform hk he f
  suffices h : 𝓕 (realize (t - s) (orderMap k e s (testData t f))) = (u : 𝓢'(E, ℂ)) by
    simpa only [fourierInv_fourier_eq, Lp.fourierInv_toTemperedDistribution_eq, realize_zero, u]
      using congrArg (fun g : 𝓢'(E, ℂ) => 𝓕⁻ g) h
  rw [realize_fourier]
  ext φ
  rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [orderMap_test hk he hs hs' hm t f, hu] with ξ hξ hξ'
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), hξ, hξ']
  simp only [smul_eq_mul]
  have hw := congrArg Complex.ofReal (undo_weight (t - s) ξ)
  rw [Complex.ofReal_mul, Complex.ofReal_one] at hw
  rw [mul_right_comm _ (φ ξ), ← mul_assoc, hw, one_mul, mul_comm]

end NonLocalLib.Kernel.RadialDerivative
