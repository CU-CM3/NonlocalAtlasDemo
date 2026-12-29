module
public import NonLocalLib.Kernel.ScreenL1
public import NonLocalLib.Kernel.SectionDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local criterion for first-order mean differentiability from test variations of vanishing density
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

def meanFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (2 * 2^finrank ℝ E + 5 * (6:ℝ)^finrank ℝ E) / volume.real (ball (0:E) 1)

theorem screening.mean_estimate (h : screening f x s K) (hi : Integrable f volume)
    (hx : screenPoint f x) (hK : 0 ≤ K) (hr : 0 < r) (hs : 3*r ≤ s) :
    (⨍ z in ball x r, ‖f z - f x‖ / r) ≤ K * meanFactor E := by
  have hv := unit_ball_positive E
  have ht := h.integral_bound hi hx hK hr hs
  rw [setAverage_eq,smul_eq_mul,integral_div,inv_mul_eq_div]
  rw [ball_scaling x hr] at ht ⊢
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht hr.le)
    (by positivity : 0 ≤ r ^ finrank ℝ E * volume.real (ball (0:E) 1))).trans_eq ?_
  rw [rate,meanFactor,mul_pow]
  field_simp

def negligibleVariation (f : E → ℝ) (x : E) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ s : ℝ, 0 < s ∧ screening f x s K

theorem negligibleVariation.mean_limit (h : negligibleVariation f x) (hi : Integrable f volume) (hx : screenPoint f x) :
    Tendsto (fun r : ℝ => ⨍ z in ball x r, ‖f z - f x‖ / r) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < meanFactor E := by
    have := unit_ball_positive E
    unfold meanFactor
    positivity
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (average_nonneg fun _ => div_nonneg (norm_nonneg _) (le_of_lt hr))
  intro b hb
  obtain ⟨s,hs,hh⟩ := h (b/2/meanFactor E) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < s/3 by positivity))] with r hr hr'
  have h' := hh.mean_estimate hi hx (by positivity) hr (by linarith [show r < s/3 from hr'])
  rw [div_mul_cancel₀ _ hp.ne'] at h'
  exact h'.trans_lt (half_lt_self hb)

#print axioms screening.mean_estimate
#print axioms negligibleVariation.mean_limit

end NonLocalLib.Kernel.Slicing
