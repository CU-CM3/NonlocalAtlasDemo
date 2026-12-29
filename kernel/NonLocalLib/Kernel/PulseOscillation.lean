module
public import NonLocalLib.Kernel.ScreenBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillation control for one additional compact regularization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

theorem screen_mean (hr : 0 < r) (hf : Continuous f) (x : E)
    (hb : ∀ y ∈ closedBall x r, |f y - f x| ≤ M) :
    |smoothScreen f hr x - f x| ≤ M := by
  have hd := pulse_data E hr
  have hi : Integrable (fun y => (f (x-y) - f x) * pulse E hr y) volume :=
    (((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
      hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left
  have hp : Integrable (fun y => f (x-y) * pulse E hr y) volume :=
    ((hf.comp (continuous_const.sub continuous_id)).mul
      hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left
  have he : smoothScreen f hr x - f x = ∫ y, (f (x-y) - f x) * pulse E hr y := by
    simp only [sub_mul]
    rw [integral_sub hp (hd.2.2.1.const_mul _),integral_const_mul,hd.2.2.2.1,mul_one,
      smoothScreen,convolution_eq_swap]
    rfl
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hl := integral_mono hi.norm (hd.2.2.1.const_mul M)
    (show (fun y => ‖(f (x-y) - f x) * pulse E hr y‖) ≤ fun y => M * pulse E hr y from by
      intro y
      dsimp only
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pulse_bounds hr y).1]
      by_cases hy : pulse E hr y = 0
      · simp [hy]
      have hz := subset_tsupport (pulse E hr) (show y ∈ Function.support _ from hy)
      rw [hd.2.2.2.2,mem_closedBall,dist_zero_right] at hz
      exact mul_le_mul_of_nonneg_right (hb _ (by
        rw [mem_closedBall,dist_comm,dist_eq_norm,sub_sub_cancel]; exact hz))
        (pulse_bounds hr _).1)
  rw [integral_const_mul,hd.2.2.2.1,mul_one] at hl
  exact hl

#print axioms screen_mean

end NonLocalLib.Kernel.Slicing
