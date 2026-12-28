module

public import NonLocalLib.Application.A7FifthLogDominance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Uniformly integrable low-frequency envelope

Control the two exponents separately outside unit scaled radius.
On the remaining ball the absolute difference is bounded by two.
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

variable {c : ℝ}

def lowLog (J : X → ℝ) (c r t : ℝ) (ξ : X) :=
  inside J 2 (logHeat c * log t) r t ((scale t)⁻¹ • ξ)

def envelope (c : ℝ) (ξ : X) :=
  2 * exp (c/4) * exp (-(c/4 * (2*π*‖ξ‖)))

theorem envelope_integrable [Nontrivial X] (hc : 0 < c) :
    Integrable (envelope (X:=X) c) := by
  have h := exponential_integrable X (a:=1) (b:=c/4 * (2*π)) one_pos (by positivity)
  unfold envelope
  simpa only [Real.rpow_one,mul_assoc (c/4)] using h.const_mul (2 * exp (c/4))

theorem log_bound (h : Law J) (hc : 0 < c) (hr : LogBound J c r)
    (ht : exp 1 < t) (hx : ξ ≠ 0) :
    lowLog J c r t ξ ≤ envelope c ξ := by
  have ht' := (one_lt_exp_iff.mpr one_pos).trans ht
  have hp := zero_lt_one.trans ht'
  have hl := log_pos ht'
  have ha : 0 < logHeat c * log t := by unfold logHeat coefficientInCycles; positivity
  let y := (scale t)⁻¹ • ξ
  let z := 2*π*‖ξ‖
  have hz : 0 < z := mul_pos (by positivity) (norm_pos_iff.mpr hx)
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero (scale_pos ht').ne') hx
  change (Metric.ball (0:X) r).indicator (delta J 2 (logHeat c * log t) t) y ≤
    2 * exp (c/4) * exp (-(c/4 * z))
  by_cases he : y ∈ Metric.ball (0:X) r
  · rw [indicator_of_mem he, mul_assoc,← exp_add]
    by_cases hz' : 1 ≤ z
    · obtain ⟨hy₁,hy₂⟩ := hr y hy (by simpa using he)
      have hyz : 2*π*‖y‖ = z / scale t := by
        rw [show ‖y‖ = _ from scaled_norm ht' ξ,← mul_div_assoc]
      rw [hyz] at hy₁
      have hd := log_scale_bound ht hz' hy₁
      have hsh : z / 2 ≤ shape ‖y‖ * t := by
        apply le_of_mul_le_mul_right _ hl
        rw [shape,hyz]
        linarith only [hd]
      have h₁ : c / 4 * z ≤ loss J y * t := by
        have hb := mul_le_mul_of_nonneg_left hsh (half_pos hc).le
        have he' := mul_le_mul_of_nonneg_right hy₂ hp.le
        linarith
      have h₂ : c / 4 * z ≤ logHeat c * log t * ‖y‖ ^ (2:ℝ) * t := by
        rw [show logHeat c * log t * ‖y‖ ^ (2:ℝ) * t = c / 2 * z ^ 2 from
          log_heat_eq c ht' ξ]
        have ht2 := mul_le_mul_of_nonneg_left (show z ≤ z^2 by nlinarith) hc.le
        linarith [mul_pos hc hz]
      rw [delta,abs_le]
      have e₁ := exp_le_exp.mpr (show -(loss J y * t) ≤ c/4 + -(c/4*z) by linarith)
      have e₂ := exp_le_exp.mpr
        (show -(logHeat c * log t * ‖y‖ ^ (2:ℝ) * t) ≤ c/4 + -(c/4*z) by linarith)
      constructor <;> linarith [exp_pos (-(loss J y*t)),
        exp_pos (-(logHeat c * log t * ‖y‖ ^ (2:ℝ) * t))]
    apply (delta_two h 2 ha hp.le y).trans
    exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by nlinarith))
  rw [indicator_of_notMem he]
  positivity

#print axioms log_bound

end NonLocalLib.Application.A7.Fifth
