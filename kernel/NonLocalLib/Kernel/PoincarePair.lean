module
public import NonLocalLib.Kernel.TestMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local variation bounds the weak error of smoothing at the radius of the ball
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

variable {f g u v : E → ℝ} {s t a b K M : ℝ} {y z p : E}

theorem regular_integrable (hi : Integrable f volume) (hr : 0 < r) :
    Integrable (smoothScreen f hr) volume :=
  hi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (pulse_data E hr).2.2.1

theorem screening.test_estimate (h : screening f x s K) (hi : Integrable f volume)
    (hK : 0 ≤ K) (hr : 0 < r) (hs : 2*r ≤ s)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g)
    (ht : tsupport g ⊆ ball x r) (hb : ∀ z, |g z| ≤ 1) :
    |∫ z, (f z - smoothScreen f hr z) * g z| ≤ K * (2*r)^finrank ℝ E * r := by
  obtain ⟨hd,hc⟩ := reflected_good hg hk
  have he := pulse_data E hr
  have ho : Continuous (mix f (reflected g)) :=
    hc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hi.locallyIntegrable hd.continuous
  have hu := screen_mean hr ho 0 (M := K * (2*r)^finrank ℝ E * r) (by
    intro y hy
    rw [← Real.norm_eq_abs]
    have ha := (convex_closedBall (0:E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (mix_derivative hi hd hc z).1.hasFDerivAt.hasFDerivWithinAt)
      (fun _ hz => h.mix_bound hi hK hr hs hg hk ht hb hz) (mem_closedBall_self hr.le) hy
    rw [← dist_eq_norm y 0] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (by positivity)))
  change |mix (mix f (reflected g)) (pulse E hr) 0 - _| ≤ _ at hu
  rw [mix_exchange hi hd.continuous hc he.1.continuous he.2.1,mix_at_zero,mix_at_zero,
    abs_sub_comm] at hu
  have hB (z : E) : ‖g z‖ ≤ 1 := hb z
  simp only [sub_mul]
  rw [integral_sub (hi.mul_bdd hg.continuous.aestronglyMeasurable (Eventually.of_forall hB))
    ((regular_integrable hi hr).mul_bdd hg.continuous.aestronglyMeasurable (Eventually.of_forall hB))]
  exact hu

#print axioms regular_integrable
#print axioms screening.test_estimate

end NonLocalLib.Kernel.Slicing
