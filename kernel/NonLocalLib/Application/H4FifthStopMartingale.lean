module

public import NonLocalLib.Application.H4FifthStopExpectation
public import NonLocalLib.Application.H4FifthStopPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Stopping the sine martingale at the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Stop
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {τ : Ω → ℝ} {X : Ω × ℝ → ℝ} {t h a : ℝ}
open ProbabilityTheory
namespace Brownian
variable (b : Brownian P τ X)

def lifted (X : Ω × ℝ → ℝ) (k : ℝ) (p : Ω × ℝ) := exp (k^2 * p.2)*sin (k*X p)

include b

theorem martingale (k : ℝ) : Process P τ (lifted X k) := by
  refine ⟨?_,b.clock,b.positive,?_,?_,?_⟩
  · exact (measurable_const.mul measurable_snd).exp.mul
      (continuous_sin.measurable.comp (measurable_const.mul b.measurable))
  · filter_upwards [b.paths] with ω hω
    exact (continuous_const.mul continuous_id).rexp.mul
      (continuous_sin.comp (continuous_const.mul hω))
  · intro T
    refine ⟨exp (k^2*T),(exp_pos _).le,fun ω s hs => ?_⟩
    rw [lifted,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (sq_nonneg k)))
  intro s r hs hr
  have hv (w : ℝ) : (∫ ω, alive τ (lifted X k) s w ω ∂P) =
      exp (k^2*w)*(∫ ω, seen X τ k s w ω ∂P).im := by
    rw [b.imaginary,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hc : s < τ ω <;> simp [alive,hc,lifted]
  rw [hv,hv,b.phase_step k hs hr,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    mul_zero,zero_add,mul_comm _ (exp _),← mul_assoc,← exp_add]
  ring_nf

theorem stopped_sine (k x : ℝ) (ht : 0 < t)
    (hx : ∀ᵐ ω ∂P, X (ω,0) = x)
    (hb : ∀ᵐ ω ∂P, sin (k*X (ω,τ ω)) = 0) :
    (∫ ω, if t < τ ω then sin (k*X (ω,t)) else 0 ∂P) = exp (-(k^2)*t)*sin (k*x) := by
  have hi : (∫ ω, lifted X k (ω,0) ∂P) = sin (k*x) := by
    refine Eq.trans (integral_congr_ae (g:=fun _ => sin (k*x)) ?_) ?_
    · filter_upwards [hx] with ω hω
      simp [lifted,hω]
    simp
  rw [← hi,← (b.martingale k).stopped ht,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hb] with ω hω
  rcases lt_or_ge t (τ ω) with hs|hs
  · rw [ite_eq_left hs,min_eq_right hs.le,lifted,← mul_assoc,← exp_add,
      neg_mul,neg_add_cancel,exp_zero,one_mul]
  rw [ite_eq_right (not_lt.mpr hs),min_eq_left hs,lifted,hω,mul_zero,mul_zero]

#print axioms stopped_sine

end Brownian
end Stop

end NonLocalLib.Application.H4.Fifth
