module

public import NonLocalLib.Application.A7FifthZoom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Truncation at a fixed physical frequency

Split the multiplier error before rescaling. The inside piece is
bounded by the fractional heat envelope. The exterior piece has a
uniform spectral gap for both equations.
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

def delta (J : X → ℝ) (a A t : ℝ) (ξ : X) :=
  |exp (-(loss J ξ * t)) - exp (-(A * ‖ξ‖ ^ a * t))|

def inside (J : X → ℝ) (a A r t : ℝ) (ξ : X) :=
  (Metric.ball (0:X) r).indicator (delta J a A t) ξ

def lowCoefficient (J : X → ℝ) (a A r t : ℝ) (ξ : X) :=
  inside J a A r t ((zoom a t)⁻¹ • ξ)

theorem delta_measurable (h : Law J) (a A t : ℝ) : Measurable (delta J a A t) := by
  have hm := h.continuous.measurable
  unfold delta
  fun_prop

theorem inside_measurable (h : Law J) (a A r t : ℝ) :
    Measurable (inside J a A r t) :=
  (delta_measurable h a A t).indicator Metric.isOpen_ball.measurableSet

theorem inside_nonneg (J : X → ℝ) (a A r t : ℝ) (ξ : X) :
    0 ≤ inside J a A r t ξ := indicator_nonneg (fun _ _ => abs_nonneg _) _

def LocalBound (J : X → ℝ) (a A r : ℝ) :=
  ∀ ξ : X, ξ ≠ 0 → ‖ξ‖ < r → A / 2 * ‖ξ‖ ^ a ≤ loss J ξ

theorem low_bound (ha : 0 < a) (hA : 0 < A) (hr : LocalBound J a A r)
    (ht : 0 < t) (hx : ξ ≠ 0) :
    lowCoefficient J a A r t ξ ≤ 2 * exp (-(A/2 * ‖ξ‖ ^ a)) := by
  let y := (zoom a t)⁻¹ • ξ
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero (zoom_pos a ht).ne') hx
  change (Metric.ball (0:X) r).indicator (delta J a A t) y ≤ _
  by_cases e : y ∈ Metric.ball (0:X) r
  · have h₁ := mul_le_mul_of_nonneg_right
      (hr y hy (by simpa only [Metric.mem_ball,dist_zero_right] using e)) ht.le
    have hp : ‖y‖ ^ a * t = ‖ξ‖ ^ a := zoom_power ha ht ξ
    rw [mul_assoc,hp] at h₁
    rw [indicator_of_mem e,delta,mul_assoc A,hp,abs_le]
    have h₂ := mul_le_mul_of_nonneg_right (half_le_self hA.le) (Real.rpow_nonneg (norm_nonneg ξ) a)
    have hl := exp_le_exp.mpr (neg_le_neg h₁)
    have hh := exp_le_exp.mpr (neg_le_neg h₂)
    constructor <;> linarith [exp_pos (-(loss J y * t)),exp_pos (-(A * ‖ξ‖ ^ a)),
      exp_pos (-(A / 2 * ‖ξ‖ ^ a))]
  rw [indicator_of_notMem e]
  positivity

theorem low_tendsto (g : Expansion J a A) (ha : 0 < a) (hr : 0 < r) (hx : ξ ≠ 0) :
    Tendsto (fun t => lowCoefficient J a A r t ξ) atTop (𝓝 0) := by
  have hl := (((g.scaled ha hx).neg.rexp).sub_const (exp (-(A * ‖ξ‖^a)))).abs
  rw [sub_self,abs_zero] at hl
  refine hl.congr' ?_
  filter_upwards [(zoom_zero ha ξ).eventually (Metric.ball_mem_nhds _ hr),
    eventually_gt_atTop (0:ℝ)] with t he ht
  rw [lowCoefficient,inside,indicator_of_mem he,delta,mul_assoc A,zoom_power ha ht ξ]

#print axioms low_bound
#print axioms low_tendsto

end NonLocalLib.Application.A7.Fifth
