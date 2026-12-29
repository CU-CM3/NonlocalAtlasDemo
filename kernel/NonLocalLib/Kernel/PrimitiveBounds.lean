module
public import NonLocalLib.Kernel.PrimitiveJump
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth estimates for cumulative functions and their regular part
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

def variationMass (μ : Measure ℝ) (g : ℝ → ℝ) := μ.withDensity (fun x => ENNReal.ofReal ‖g x‖)

theorem finite_variation (hg : Integrable g μ) : IsFiniteMeasure (variationMass μ g) := by
  constructor
  rw [variationMass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simpa only [HasFiniteIntegral,ofReal_norm] using hg.2

theorem variation_bound (hg : Integrable g μ) (h : a ≤ b) :
    ‖cumulative μ g b - cumulative μ g a‖ ≤ (variationMass μ g).real (Icc a b) := by
  let := finite_variation hg
  rw [cumulative,cumulative,intervalIntegral.integral_Iio_sub_Iio hg.integrableOn h]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  rw [← withDensity_apply _ measurableSet_Ico]
  exact ENNReal.toReal_mono (measure_ne_top (variationMass μ g) _) (measure_mono Ico_subset_Icc_self)

theorem diff_regular (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, HasDerivAt (cumulative volume f) (f x) x := by
  have he : cumulative volume f =
      fun x => (∫ t in (0:ℝ)..x, f t) + ∫ t in Iic (0:ℝ), f t := by
    funext x
    rw [cumulative,← integral_Iic_eq_integral_Iio,
      ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,sub_add_cancel]
  rw [he]
  exact (LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable).mono fun _ hx => (hx 0).add_const _

#print axioms finite_variation
#print axioms variation_bound
#print axioms diff_regular

end NonLocalLib.Kernel.Slicing
