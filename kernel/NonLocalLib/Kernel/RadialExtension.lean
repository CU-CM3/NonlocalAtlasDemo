module

public import NonLocalLib.Kernel.RadialOrderMap
import Mathlib.Tactic.FunProp

/-!
# Uniqueness of the continuous extensions of a radial derivative

Density is needed in the weighted norm of the input. Applying the
inverse Bessel potential to Schwartz data supplies the required dense
set at every real order.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap

namespace NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e : E} {s : ℝ}

/-- The inverse order-t chart of a Schwartz function is still Schwartz. -/
theorem testData_surj_on_tests (t : ℝ) (ψ : 𝓢(E, ℂ)) :
    ∃ f : 𝓢(E, ℂ), testData t f = ψ.toLp 2 := by
  let a := fun ξ : E => (((1 + ‖ξ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ)
  refine ⟨SchwartzMap.fourierMultiplierCLM ℂ a (𝓕⁻ ψ), ?_⟩
  apply realize_injective t
  rw [realize_testData, realize, Lp.fourierInv_toTemperedDistribution_eq,
    SchwartzMap.toLp_fourierInv_eq, Lp.toTemperedDistribution_toLp_eq, besselPotential,
    fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop)]

theorem testData_dense (t : ℝ) : DenseRange (testData (E := E) t) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  intro u
  refine closure_mono ?_ (hd u)
  rintro _ ⟨ψ, rfl⟩
  exact testData_surj_on_tests t ψ

theorem chart_ext (t : ℝ) {A B : Data E →L[ℂ] Data E}
    (h : ∀ φ : 𝓢(E, ℂ), A (testData t φ) = B (testData t φ)) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  exact (testData_dense t).induction_on (p := fun x => A x = B x) u
    (isClosed_eq A.continuous B.continuous) h

/-- There is a unique bounded operator whose inverse Fourier transform
on order-one test data is the actual centered physical integral. -/
theorem unique_first (hk : Isotropic.Profile E k) (he : ‖e‖ = 1)
    (T : Data E →L[ℂ] Data E)
    (hT : ∀ ψ : 𝓢(E, ℂ), ⇑(𝓕⁻ (T (testData 1 ψ)) : Data E) =ᵐ[volume] derivative k e ψ) :
    T = component k e := by
  refine chart_ext 1 fun φ => ?_
  have h : (𝓕⁻ (T (testData 1 φ)) : Data E) = 𝓕⁻ (component k e (testData 1 φ)) :=
    Lp.ext ((hT φ).trans (component_test hk he φ).symm)
  simpa only [fourier_fourierInv_eq] using congrArg (fun v : Data E => 𝓕 v) h

/-- An extension between arbitrary orders is also fixed by its test action. -/
theorem unique_order (hk : Isotropic.Profile E k) (he : ‖e‖ = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := E) k s))
    (t : ℝ) (T : Data E →L[ℂ] Data E)
    (hT : ∀ ψ : 𝓢(E, ℂ), realize (t - s) (T (testData t ψ)) =
      realize 0 (component k e (testData 1 ψ))) :
    T = orderMap k e s := by
  refine chart_ext t fun φ => realize_injective (t - s) ?_
  rw [hT, orderMap_realize hk he hs hs' hm]

theorem order_one (hk : Isotropic.Profile E k) (e : E) : orderMap k e 1 = component k e := by
  have h : cost E k 1 = Module.finrank ℝ E * (2 * Real.pi) := by
    simp only [cost, moment, one_add_one_eq_two, Real.rpow_two, Real.rpow_one, hk.normalized]
  rw [orderMap, h, component]

/-- The order-s and order-one realizations agree as distributions on every
input of order t, even though their output norms differ. -/
theorem order_consistent (hk : Isotropic.Profile E k) (he : ‖e‖ = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := E) k s))
    (t : ℝ) (u : Data E) :
    realize (t - s) (orderMap k e s u) = realize (t - 1) (component k e u) := by
  have h₁ : Integrable (moment (E := E) k 1) := by
    unfold moment
    simpa only [one_add_one_eq_two, Real.rpow_two] using hk.finite
  refine (testData_dense t).induction_on
    (p := fun x => realize (t - s) (orderMap k e s x) =
      realize (t - 1) (component k e x)) u ?_ ?_
  · exact isClosed_eq ((realizeL (t - s)).continuous.comp (orderMap k e s).continuous)
      ((realizeL (t - 1)).continuous.comp (component k e).continuous)
  · intro φ
    rw [← order_one hk e, orderMap_realize hk he hs hs' hm,
      orderMap_realize hk he zero_le_one le_rfl h₁]

end NonLocalLib.Kernel.RadialDerivative
