module

public import NonLocalLib.Application.H4FifthComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Time differentiation with a spatially almost-everywhere majorant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [CompactSpace D] {ν : Measure D} [IsFiniteMeasure ν]
    {u d : ℝ × D → ℝ} {β t a : ℝ} {ψ : C(D,ℝ)}

/-- The growth condition may hold off a spatial null set. In
particular no continuity of the time derivative at the spatial
boundary is required. Values at negative times can be extended
constantly for the state and by zero for the derivative. -/
structure Interior (ν : Measure D) (β : ℝ) (u d : ℝ × D → ℝ) : Prop where
  state : Continuous u
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |u p| ≤ M
  measurable : Measurable d
  growth : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂ν, ∀ s > 0, |d (s,z)| ≤ M * s^(β-1)
  derivative : ∀ᵐ z ∂ν, ∀ s > 0, HasDerivAt (fun r => u (r,z)) (d (s,z)) s

def testValue (ν : Measure D) (ψ : C(D,ℝ)) (u : ℝ × D → ℝ) (s : ℝ) :=
  ∫ z, ψ z * u (s,z) ∂ν

omit [CompactSpace D] in
theorem test_meas (hd : Measurable d) (ψ : C(D,ℝ)) :
    Measurable (testValue ν ψ d) :=
  ((ψ.continuous.measurable.comp measurable_snd).mul hd).stronglyMeasurable.integral_prod_right'.measurable

theorem test_int (ν : Measure D) [IsFiniteMeasure ν] (ψ : C(D,ℝ)) :
    Integrable ψ ν := ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace Interior

variable (h : Interior ν β u d)
include h

theorem curve (ψ : C(D,ℝ)) : Curve (testValue ν ψ u) := by
  obtain ⟨M,hM,hb⟩ := h.bounded
  have hi := (test_int ν ψ).norm.mul_const M
  have hh (s : ℝ) (z : D) : ‖ψ z * u (s,z)‖ ≤ ‖ψ z‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hq (s : ℝ) : ‖testValue ν ψ u s‖ ≤ ∫ z, ‖ψ z‖ * M ∂ν :=
    norm_integral_le_of_norm_le hi (Eventually.of_forall (hh s))
  refine ⟨continuous_iff_continuousAt.mpr ?_,_,(norm_nonneg _).trans (hq 0),hq⟩
  intro s
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖ψ z‖ * M)
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t =>
      Eventually.of_forall (hh t)) hi (Eventually.of_forall fun z => ?_)
  · exact (ψ.continuous.mul (h.state.comp (continuous_const.prodMk
      continuous_id))).aestronglyMeasurable
  exact (continuous_const.mul (h.state.comp
    (continuous_id.prodMk continuous_const))).continuousAt

theorem test_derivative (hβ : β < 1) (ψ : C(D,ℝ)) (ht : 0 < t) :
    HasDerivAt (testValue ν ψ u) (testValue ν ψ d t) t := by
  obtain ⟨M,hM,hb⟩ := h.growth
  let B := M * (t/2)^(β-1)
  have hi := (test_int ν ψ).norm.mul_const B
  have hc (s : ℝ) : Continuous (fun z => ψ z * u (s,z)) :=
    ψ.continuous.mul (h.state.comp (continuous_const.prodMk continuous_id))
  have hm : Measurable (fun z => ψ z * d (t,z)) :=
    ψ.continuous.measurable.mul (h.measurable.comp (measurable_const.prodMk measurable_id))
  have ht' := half_pos ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s z => ψ z * u (s,z)) (F':=fun s z => ψ z * d (s,z))
    (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hm.aestronglyMeasurable ?_ hi ?_).2
  · filter_upwards [hb] with z hz
    intro r hr
    rw [norm_mul,Real.norm_eq_abs (d _)]
    exact mul_le_mul_of_nonneg_left ((hz r (ht'.trans hr)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht' (le_of_lt hr)
        (sub_nonpos.mpr hβ.le)) hM)) (norm_nonneg _)
  filter_upwards [h.derivative] with z hz
  intro r hr
  exact (hz _ (ht'.trans hr)).const_mul _

#print axioms test_derivative

end Interior
end Unique

end NonLocalLib.Application.H4.Fifth
