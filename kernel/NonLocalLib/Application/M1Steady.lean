module

public import NonLocalLib.Application.M1
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# M1 · Continuity at equilibrium including the threshold

Use the finite measure of the periodic cell. The periodized Gaussian
is used only through bounded continuity and its prescribed mass. There
is no need to assert that the chemical potential is constant. Its
harmonicity supplies the continuity needed for cubic inversion.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M1

open MeasureTheory InnerProductSpace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {u : E → ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem weighted_integrable (J : BoundedContinuousFunction E ℝ) (hu : Integrable u μ) (x : E) :
    Integrable (fun y => J (x-y) * u y) μ := by
  have h : Continuous (fun y => J (x-y)) := J.continuous.comp (continuous_const.sub continuous_id)
  refine (hu.norm.const_mul ‖J‖).mono'
    (h.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (J.norm_coe_le_norm _) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem continuous_smoothing (J : BoundedContinuousFunction E ℝ) (hu : Integrable u μ) :
    Continuous (fun x => ∫ y, J (x-y) * u y ∂μ) := by
  apply continuous_of_dominated (F := fun x y => J (x-y) * u y)
    (fun x => (weighted_integrable J hu x).aestronglyMeasurable)
    _ (hu.norm.const_mul ‖J‖)
  · filter_upwards with y
    exact (J.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const
  · intro x
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (J.norm_coe_le_norm _) (norm_nonneg _)

-- claim: M1-result-6@1
/-- Proposition 5.2, p. 14. A classical periodic equilibrium has harmonic
chemical potential, expressed here with the original difference integral.
A bounded continuous kernel of the given mass includes the smooth
periodized Gaussian. We prove continuity of the convolution for an
integrable state and of the state itself even when δ = 2ε. -/
theorem periodicEquilibrium [IsFiniteMeasure μ] {δ ε : ℝ}
    (hd : 0 < δ) (h : δ ≤ 2 * ε) (J : BoundedContinuousFunction E ℝ)
    (mass : ∀ x, (∫ y, J (x-y) ∂μ) = 4 / δ ^ 2) (hu : Integrable u μ)
    (steady : HarmonicOnNhd (fun x =>
      u x ^ 3 - u x + ε ^ 2 * ∫ y, J (x-y) * (u x - u y) ∂μ) univ) :
    Continuous u := by
  let P := fun x => u x ^ 3 - u x + ε ^ 2 * ∫ y, J (x-y) * (u x - u y) ∂μ
  have hp : Continuous P := continuousOn_univ.mp steady.continuousOn
  have hc := hp.add ((continuous_smoothing J hu).const_mul (ε ^ 2))
  refine continuousSteady hd h u _ hc (fun x => ?_)
  have hi : Integrable (fun y => J (x-y)) μ := by
    have cont : Continuous (fun y => J (x-y)) := J.continuous.comp (continuous_const.sub continuous_id)
    apply (integrable_const ‖J‖).mono' cont.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _ => J.norm_coe_le_norm _
  change _ = (u x ^ 3 - u x + ε ^ 2 * ∫ y, J (x-y) * (u x - u y) ∂μ) +
    ε ^ 2 * ∫ y, J (x-y) * u y ∂μ
  rw [show (fun y => J (x-y) * (u x - u y)) =
      (fun y => J (x-y) * u x - J (x-y) * u y) from funext fun y => mul_sub _ _ _,
    integral_sub (hi.mul_const (u x)) (weighted_integrable J hu x),
    integral_mul_const, mass x]
  ring

#print axioms periodicEquilibrium

end NonLocalLib.Application.M1
