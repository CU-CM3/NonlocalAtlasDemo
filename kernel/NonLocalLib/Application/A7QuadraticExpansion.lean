module

public import NonLocalLib.Application.A7FifthAngular
public import NonLocalLib.Kernel.RadialMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import NonLocalLib.Application.A7AngularLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A sinc formula at low frequencies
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

theorem cosine_rescale {r : ℝ} (hr : r ≠ 0) (u : ℝ) :
    (1-cos (r*u))/r^2 = (u^2/2) * sinc (r*u/2)^2 := by
  by_cases hu : u = 0
  · simp [hu]
  have he : cos (r*u) = 1-2*sin (r*u/2)^2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
      cos_two_mul_eq_one_sub (r*u/2)
  rw [he,sinc_of_ne_zero (by positivity : r*u/2 ≠ 0)]
  field_simp
  ring

theorem quadratic_expansion (h : Law J) (hr : Radial J) {e : X} (he : ‖e‖ = 1)
    (hJ : Continuous J) (hc : HasCompactSupport J) :
    angularExpansion J 2 (∫ x, J x*(⟪x,e⟫^2/2)) := by
  let f := fun x => J x*(⟪x,e⟫^2/2)
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (hc.mul_right)
  let g := fun (ξ x : X) => f x * sinc (‖ξ‖*⟪x,e⟫/2)^2
  have ht : Tendsto (fun ξ => ∫ x, g ξ x) (𝓝[≠] (0:X)) (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_) hi.norm ?_
    · exact (hf.mul ((continuous_sinc.comp (by fun_prop)).pow 2)).aestronglyMeasurable
    · filter_upwards with x
      unfold g
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (abs_sinc_le_one _))
    filter_upwards with x
    have hcont : Continuous (fun ξ => g ξ x) :=
      continuous_const.mul ((continuous_sinc.comp (by fun_prop)).pow 2)
    simpa [g] using (hcont.continuousAt (x:=0)).continuousWithinAt
      (s:=({(0:X)}ᶜ : Set X)) |>.tendsto
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have heq : ‖ξ‖ = ‖‖ξ‖ • e‖ := by rw [norm_smul,norm_norm,he,mul_one]
  rw [radial_loss h hr heq,angular_loss h,Real.rpow_two,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_smul_right,mul_div_assoc,cosine_rescale hn]
  unfold g f
  ring

end NonLocalLib.Application.A7.Fifth
