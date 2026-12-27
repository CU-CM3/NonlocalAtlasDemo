module

public import NonLocalLib.Application.F1EndpointBisect
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A convex set of unit volume and its contraction about any point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module

structure Region (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] where
  ν : Measure E
  haar : ν.IsAddHaarMeasure
  Q : Set E
  convex : Convex ℝ Q
  meas : MeasurableSet Q
  unit : ν Q = 1
  diameter : ℝ
  one : 1 ≤ diameter
  width : ∀ x ∈ Q, ∀ y ∈ Q, ‖x-y‖ ≤ diameter

namespace Region
variable (D : Region E)
attribute [instance] Region.haar

def μ : Measure E := D.ν.restrict D.Q

instance : IsProbabilityMeasure D.μ where
  measure_univ := by rw [μ,Measure.restrict_apply MeasurableSet.univ,univ_inter,D.unit]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem support : ∀ᵐ x ∂D.μ, x ∈ D.Q := ae_restrict_mem D.meas

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem contract (hX : X ∈ D.Q) (hY : Y ∈ D.Q) (ht : t ∈ Icc (0:ℝ) 1) :
    AffineMap.homothety X t Y ∈ D.Q := by
  have h := D.convex hX hY (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
  convert h using 1
  module

theorem near (hX : X ∈ D.Q) (ht : t ∈ Icc (0:ℝ) 1) :
    t^(finrank ℝ E) ≤ D.μ.real (closedBall X (t*D.diameter)) := by
  have s : AffineMap.homothety X t '' D.Q ⊆ closedBall X (t*D.diameter) ∩ D.Q := by
    rintro _ ⟨Y,hY,rfl⟩
    refine ⟨?_,D.contract hX hY ht⟩
    rw [mem_closedBall,dist_eq_norm,AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,
      add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (D.width Y hY X hX) ht.1
  have h := measure_mono (μ := D.ν) s
  rw [Measure.addHaar_image_homothety,abs_of_nonneg (pow_nonneg ht.1 _),D.unit,mul_one,
    ← Measure.restrict_apply measurableSet_closedBall] at h
  change ENNReal.ofReal (t^finrank ℝ E) ≤ D.μ _ at h
  rw [Measure.real]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h
end Region

end NonLocalLib.Application.F1.Endpoint
