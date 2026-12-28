module

public import NonLocalLib.Application.A7FifthWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A uniform high-frequency bound and the integrable low-frequency error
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

def TailBound (J : X → ℝ) (a A r b : ℝ) :=
  ∀ ξ : X, r ≤ ‖ξ‖ → b ≤ loss J ξ ∧ b ≤ A * ‖ξ‖ ^ a

theorem tail (h : Law J) (ha : 0 < a) (hA : 0 < A) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ TailBound J a A r b := by
  obtain ⟨B,hB,hg⟩ := h.gap hr
  refine ⟨min B (A * r ^ a),lt_min hB (by positivity),fun ξ hξ => ?_⟩
  exact ⟨(min_le_left _ _).trans (hg ξ hξ),
    (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hξ ha.le) hA.le)⟩

theorem tail_estimate (hh : TailBound J a A r b) (ht : 0 ≤ t) (ξ : X)
    (he : ξ ∉ Metric.ball (0:X) r) :
    delta J a A t ξ ≤ 2 * exp (-b*t) := by
  obtain ⟨e₁,e₂⟩ := hh ξ (by simpa using he)
  rw [delta,neg_mul,abs_le]
  have h₁ := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right e₁ ht))
  have h₂ := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right e₂ ht))
  constructor <;> linarith [exp_pos (-(loss J ξ * t)),exp_pos (-(A * ‖ξ‖ ^ a * t)),
    exp_pos (-(b*t))]

theorem delta_two (h : Law J) (a : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (ξ : X) :
    delta J a A t ξ ≤ 2 := by
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (h.loss_nonneg ξ) ht))
  have h₂ := exp_le_one_iff.mpr (show -(A * ‖ξ‖ ^ a * t) ≤ 0 by
    exact neg_nonpos.mpr (by positivity))
  rw [delta,abs_le]
  constructor <;> linarith [exp_pos (-(loss J ξ * t)),exp_pos (-(A * ‖ξ‖ ^ a * t))]

theorem inside_integrable (h : Law J) (a : ℝ) (hA : 0 < A) (r : ℝ) (ht : 0 ≤ t) :
    Integrable (inside J a A r t) := by
  have hc : IntegrableOn (delta J a A t) (Metric.ball (0:X) r) := by
    refine (integrableOn_const (C:= (2:ℝ)) (measure_ball_lt_top.ne)).mono'
      (delta_measurable h a A t).aestronglyMeasurable.restrict ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs,delta,abs_abs]
    exact delta_two h a hA ht ξ
  exact hc.integrable_indicator Metric.isOpen_ball.measurableSet

#print axioms tail
#print axioms inside_integrable

end NonLocalLib.Application.A7.Fifth
