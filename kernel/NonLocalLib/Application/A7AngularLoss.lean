module

public import NonLocalLib.Application.A7FifthAngular
public import NonLocalLib.Kernel.RadialMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The quadratic expansion for compact radial densities
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open RadialMoment

theorem angular_loss (h : Law J) (ξ : X) :
    1 - (angular J ξ).re = ∫ x, J x * (1 - cos ⟪x,ξ⟫) := by
  let η := (2 * π)⁻¹ • ξ
  let g := fun x => Complex.exp ((-2 * π * ⟪x,η⟫ : ℝ) * Complex.I) • complexify J x
  have he : angular J ξ = ∫ x, g x := by rw [angular,Real.fourier_eq']
  have eq (x : X) : g x = Complex.exp ((-⟪x,ξ⟫ : ℝ) * Complex.I) * (J x : ℂ) := by
    unfold g complexify η
    rw [smul_eq_mul,real_inner_smul_right]
    congr 3
    push_cast
    field_simp
  have hi : Integrable g := by
    simp_rw [show g = _ from funext eq]
    exact (embed_integrable h.integrable).bdd_mul (c:=1)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hs := integral_sub h.integrable hi.re
  rw [h.unit,integral_re hi] at hs
  rw [he]
  refine hs.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change J x - (g x).re = _
  rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  ring

theorem radial_loss (h : Law J) (hr : Radial J) {ξ η : X} (he : ‖ξ‖ = ‖η‖) :
    1-(angular J ξ).re = 1-(angular J η).re := by
  rw [angular_loss h,angular_loss h]
  let R := (ℝ ∙ (ξ-η))ᗮ.reflection
  have hR : R ξ = η := Submodule.reflection_sub he
  have hm : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  rw [← R.measurePreserving.integral_comp hm (fun z => J z * (1-cos ⟪z,η⟫))]
  apply integral_congr_ae
  filter_upwards with z
  rw [hr (R z) z (R.norm_map _),← hR,R.inner_map_map]

end NonLocalLib.Application.A7.Fifth
