module
public import NonLocalLib.Kernel.BoxAverage
public import NonLocalLib.Kernel.TraceThin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every height above almost every Lebesgue point has vanishing mean oscillation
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

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

theorem vertical_mean (he : ‖e‖ = 1) (hg : Integrable G volume) :
    ∀ᵐ z ∂volume, ∀ t : ℝ,
    Tendsto (fun r => (∫ x in screenBox e z t r, ‖G (screenMap e x)-G z‖) /
      volume.real (ball (point e z t) r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hg.locallyIntegrable 1] with z hz t
  have ha := hz (fun _ => z) (fun r => r) (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝[>] 0)) (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (show 0 < r from hr).le)
  have hm := ha.const_mul
    (2 * volume.real (ball (0:Screen e) 1) / volume.real (ball (0:E) 1))
  rw [mul_zero] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hu := unit_ball_positive E
  have hv := unit_ball_positive (Screen e)
  have hi : IntegrableOn (fun y => ‖G y - G z‖) (closedBall z r) :=
    (hg.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  rw [(box_average he hi t hr').2,setAverage_eq,smul_eq_mul,ball_scaling _ hr',
    Measure.addHaar_real_closedBall volume z hr'.le,← dim_screen he,pow_add,pow_one]
  field_simp

#print axioms vertical_mean

end NonLocalLib.Kernel.Slicing
