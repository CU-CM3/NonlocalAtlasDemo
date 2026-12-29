module
public import NonLocalLib.Kernel.UpperDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing volume densities for a singular finite measure and for the oscillation at Lebesgue points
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

open scoped MeasureTheory
variable {μ : Measure E} {G : E → E}

def zeroDensity (x : E) (F : Set E → ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ r in 𝓝[>] (0:ℝ), F (closedBall x r) ≤ K * r ^ finrank ℝ E

theorem zeroDensity.of_ratio {F : Set E → ℝ}
    (h : Tendsto (fun r => F (closedBall x r) / volume.real (closedBall x r)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    zeroDensity x F := by
  intro k hk
  let C := (2:ℝ)^finrank ℝ E * volume.real (ball (0:E) 1)
  have hp : 0 < C := mul_pos (by positivity) (unit_ball_positive E)
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds (show 0 < k/C by positivity))]
    with r hr h'
  have hr' : 0 < r := hr
  have hv : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr').ne' measure_closedBall_lt_top.ne
  have h'' : F (closedBall x r) ≤ k/C * volume.real (closedBall x r) :=
    (div_le_iff₀ hv).mp (le_of_lt h')
  refine h''.trans ((mul_le_mul_of_nonneg_left (closed_upper hr' x)
    (show 0 ≤ k/C by positivity)).trans_eq ?_)
  change k/C * (C * _) = _
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem zeroDensity.singular [IsFiniteMeasure μ] (hs : μ ⟂ₘ volume) :
    ∀ᵐ x ∂volume, zeroDensity x μ.real := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,hs.rnDeriv_ae_eq_zero] with x hx hz
  change μ.rnDeriv volume x = 0 at hz
  rw [hz] at hx
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  apply zeroDensity.of_ratio
  simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_div,Measure.real] using hh

theorem zeroDensity.oscillation (hg : Integrable G volume) :
    ∀ᵐ x ∂volume, zeroDensity x
      (fun A => ∫ y in A, ‖G y - G x‖) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hg.locallyIntegrable]
    with x hx
  apply zeroDensity.of_ratio
  have h := hx.comp (Besicovitch.tendsto_filterAt volume x)
  simpa only [Function.comp_def,setAverage_eq,smul_eq_mul,inv_mul_eq_div] using h

#print axioms zeroDensity.of_ratio
#print axioms zeroDensity.singular
#print axioms zeroDensity.oscillation

end NonLocalLib.Kernel.Slicing
