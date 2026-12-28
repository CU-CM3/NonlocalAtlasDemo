module

public import NonLocalLib.Application.A7FifthTail
public import NonLocalLib.Application.A7FifthLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Integrated difference of the two evolution multipliers

The spatial norm will be controlled by a single integral against
the initial transform. Boundedness of the transform controls the
inner ball, integrability controls its complement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

variable {F : X → ℂ} {M : ℝ}

def gapIntegral (J : X → ℝ) (a A : ℝ) (F : X → ℂ) (t : ℝ) :=
  ∫ ξ, delta J a A t ξ * ‖F ξ‖

theorem comparison_point (hh : TailBound J a A r b) (ht : 0 ≤ t)
    (hm : ∀ ξ, ‖F ξ‖ ≤ M) (ξ : X) :
    delta J a A t ξ * ‖F ξ‖ ≤
      M * inside J a A r t ξ + 2 * exp (-b * t) * ‖F ξ‖ := by
  by_cases he : ξ ∈ Metric.ball (0:X) r
  · rw [inside,indicator_of_mem he,mul_comm M]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (hm _) (abs_nonneg _)
  rw [inside,indicator_of_notMem he,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (tail_estimate hh ht ξ he) (norm_nonneg _)

theorem gap_bound (h : Law J) (hA : 0 < A) (hh : TailBound J a A r b) (ht : 0 ≤ t)
    (hf : Integrable F) (hm : ∀ ξ, ‖F ξ‖ ≤ M) :
    gapIntegral J a A F t ≤ M * (∫ ξ, inside J a A r t ξ) +
      2 * exp (-b*t) * (∫ ξ, ‖F ξ‖) := by
  have h₁ := (inside_integrable h a hA r ht).const_mul M
  have h₂ := hf.norm.const_mul (2 * exp (-b*t))
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  exact integral_mono_of_nonneg (Eventually.of_forall fun ξ =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _)) (h₁.add h₂)
    (ae_of_all _ (comparison_point hh ht hm))

theorem gap_nonneg (J : X → ℝ) (a A : ℝ) (F : X → ℂ) (t : ℝ) :
    0 ≤ gapIntegral J a A F t :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)

#print axioms gap_bound

end NonLocalLib.Application.A7.Fifth
