module
public import NonLocalLib.Kernel.BorelMask
public import NonLocalLib.Kernel.ScreenBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds against compact tests control the integral over every Borel subset
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D A : Set E} {u f : E → ℝ} {B : ℝ}

theorem Interior.test_bound (hu : Interior D u) (hf : Integrable f volume)
    (h : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ z, |φ z| ≤ 1) → |∫ z, f z * φ z| ≤ B) :
    |∫ z, f z * u z| ≤ B := by
  induction hu with
  | test u hd hc hs hb =>
    exact h _ hd hc hs fun z => by rw [abs_of_nonneg (hb z).1]; exact (hb z).2
  | limit u v hv ht ih =>
    have hh : Tendsto (fun n => ∫ z, f z * v n z) atTop (𝓝 (∫ z, f z * u z)) := by
      apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      · exact fun n => hf.aestronglyMeasurable.mul (hv n).measurable.aestronglyMeasurable
      · exact hf.norm
      · intro n
        filter_upwards with z
        obtain ⟨hl,hr⟩ := (hv n).bound z
        rw [norm_mul,Real.norm_eq_abs (v n z),abs_of_nonneg hl]
        exact mul_le_of_le_one_right (norm_nonneg _) hr
      exact Eventually.of_forall fun z => (ht z).const_mul _
    exact le_of_tendsto hh.abs (Eventually.of_forall ih)

theorem interior_subsets (ho : IsOpen D) (ha : MeasurableSet A)
    (hf : Integrable f volume)
    (h : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ z, |φ z| ≤ 1) → |∫ z, f z * φ z| ≤ B) :
    |∫ z in D ∩ A, f z| ≤ B := by
  have ht := (mask_borel ho ha).test_bound hf h
  have he : (fun z => f z * window D A z) = (D ∩ A).indicator f := by
    funext z
    by_cases hz : z ∈ D ∩ A
    · rw [window,indicator_of_mem hz,indicator_of_mem hz,mul_one]
    rw [window,indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  rwa [he,integral_indicator (ho.measurableSet.inter ha)] at ht

#print axioms Interior.test_bound
#print axioms interior_subsets

end NonLocalLib.Kernel.Slicing
