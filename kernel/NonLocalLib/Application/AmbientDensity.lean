module
public import NonLocalLib.Application.AmbientBorel
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating a signed measure represented by a density against arbitrary continuous compact tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.BoundedTest
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν ρ : Measure X} {f φ : X → ℝ}

theorem density_test_split (hf : Integrable f μ) (hp : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x ∂μ.withDensity (fun y => ENNReal.ofReal (f y))) -
      (∫ x, φ x ∂μ.withDensity (fun y => ENNReal.ofReal (-f y))) =
        ∫ x, f x * φ x ∂μ := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal (f y)) μ := hf.aemeasurable.ennreal_ofReal
  have hn : AEMeasurable (fun y => ENNReal.ofReal (-f y)) μ :=
    hf.aemeasurable.neg.ennreal_ofReal
  have ht (g : X → ℝ) : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h₁ := ht f
  have h₂ := ht (fun x => -f x)
  let := isFiniteMeasure_withDensity_ofReal hf.2
  let hneg : IsFiniteMeasure (μ.withDensity (fun y => ENNReal.ofReal (-f y))) :=
    isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hu := (integrable_withDensity_iff_integrable_smul₀' hm h₁).mp
    (hp.integrable_of_hasCompactSupport hc)
  have hv := (integrable_withDensity_iff_integrable_smul₀' hn h₂).mp
    (hp.integrable_of_hasCompactSupport hc)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm h₁,
    integral_withDensity_eq_integral_toReal_smul₀ hn h₂,← integral_sub hu hv]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,smul_eq_mul]
  rcases le_total 0 (f x) with h|h
  · simp [ENNReal.toReal_ofReal h,ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
  simp [ENNReal.toReal_ofReal (neg_nonneg.mpr h),ENNReal.ofReal_eq_zero.mpr h]

theorem density_test [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hf : Integrable f μ) (he : ν.toSignedMeasure - ρ.toSignedMeasure = μ.withDensityᵥ f)
    (hp : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x ∂ν) - (∫ x, φ x ∂ρ) = ∫ x, f x * φ x ∂μ := by
  let P := μ.withDensity (fun y => ENNReal.ofReal (f y))
  let N := μ.withDensity (fun y => ENNReal.ofReal (-f y))
  let : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hh : ν.toSignedMeasure - ρ.toSignedMeasure = P.toSignedMeasure - N.toSignedMeasure :=
    he.trans (withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf)
  have ha : ν + N = P + ρ := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp hh
  have hi (m : Measure X) [IsFiniteMeasure m] : Integrable φ m :=
    hp.integrable_of_hasCompactSupport hc
  rw [← density_test_split hf hp hc]
  apply sub_eq_sub_iff_add_eq_add.mpr
  change (∫ x, φ x ∂ν) + (∫ x, φ x ∂N) = (∫ x, φ x ∂P) + (∫ x, φ x ∂ρ)
  rw [← integral_add_measure (hi ν) (hi N),← integral_add_measure (hi P) (hi ρ),ha]

#print axioms density_test_split
#print axioms density_test

end NonLocalLib.Application.BoundedTest
