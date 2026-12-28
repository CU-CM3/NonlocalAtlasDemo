module

public import NonLocalLib.Application.H4FifthBrownian
public import NonLocalLib.Application.H4Brownian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The folded Brownian density and the killed semigroup
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
open NonLocalLib.Kernel.RandomTime
variable {Ξ S : Type*} [MeasurableSpace Ξ] [MeasurableSpace S]
  {R : Measure Ξ} [IsProbabilityMeasure R] {X : Ξ × ℝ → S}
  {τ : Ξ → ℝ} {f : S → ℝ} {C : ℝ} {e : E →L[ℝ] ℝ}


open ProbabilityTheory Real NonLocalLib.Kernel.RandomTime

theorem gaussian_pdf (ht : 0 < t) (z : ℝ) :
    gaussianPDFReal 0 (2*t).toNNReal z = exp (-(z^2)/(4*t))/(2*√(π*t)) := by
  rw [gaussianPDFReal,Real.coe_toNNReal _ (by positivity),sub_zero,
    show 2*π*(2*t)=2^2*(π*t) by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),show 2*(2*t) = 4*t by ring]
  ring

theorem gaussian_density {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hb : ∀ s, |g s| ≤ M) (ht : 0 < t) :
    (∫ z, g |z| ∂gaussianReal 0 (2*t).toNNReal) =
      ∫ s in Ioi 0, g s * (exp (-(s^2)/(4*t)) / √(π*t)) := by
  have hn : (2*t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hi : Integrable (fun z : ℝ => g |z| * gaussianPDFReal 0 (2*t).toNNReal z) := by
    refine ((integrable_gaussianPDFReal 0 (2*t).toNNReal).norm.const_mul M).mono'
      ((hg.comp continuous_abs.measurable).mul (measurable_gaussianPDFReal _ _)
        |>.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs (g _)]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  rw [integral_gaussianReal_eq_integral_smul hn]
  simp only [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _) (g _)]
  simp only [gaussian_pdf ht]
  simp_rw [gaussian_pdf ht] at hi
  exact H4Brownian.folded _ hi

-- claim: H4-t4-1@1
/-- The last integral of (4.2) proved from the stable exponent.
Boundedness of the data gives the required integrability. -/
theorem brownian_integral (H : Stable P U (1/2))
    (hx : Measurable X) (hτ : Measurable τ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    (ht : 0 < t) :
    (∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P) =
      ∫ s in Ioi 0, heat R X τ f s * (exp (-(s^2)/(4*t)) / √(π*t)) := by
  rw [mix_integral R P (killed_measurable hx hτ hf) (H.meas t) (killed_bound hb),H.folded ht]
  have hh := heat_measurable R hx hτ hf
  change (∫ s, heat R X τ f s ∂(gaussianReal 0 (2*t).toNNReal).map abs) = _
  rw [integral_map continuous_abs.measurable.aemeasurable hh.aestronglyMeasurable]
  exact gaussian_density hh (heat_bound R hb) ht

#print axioms brownian_integral

end NonLocalLib.Application.H4.Fifth
