module

public import NonLocalLib.Application.N7Smoothing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# N7 · Interior regularity, including a nonmatching cutoff slope
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7Interior
open Set MeasureTheory ContinuousLinearMap
open scoped NNReal

-- claim: N7-result-2@2
/-- Theorem 2.2 and equations (2.6)–(2.7) for a Lipschitz cutoff.
The gradient is allowed to jump on a null set. The right-hand side
is C¹ inside the domain and the pointwise equation fixes the solution
representative there. No boundary derivative of the solution is used. -/
theorem interior_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u b k : E → ℝ} {G : E → E →L[ℝ] ℝ} {L : ℝ≥0} {δ : ℝ}
    (hu : Integrable u) (kG : Profile k G L)
    (cut : ∀ x, δ ≤ ‖x‖ → k x = 0) (even : ∀ x, k (-x) = k x)
    (norm : (∫ x, k x) = 1) (load : ContDiffOn ℝ 1 b Ω)
    (eq : ∀ x ∈ Ω, (∫ y, (u x - u y) * k (y - x)) = b x) :
    ContDiffOn ℝ 1 u Ω := by
  have support : HasCompactSupport k := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) δ)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (cut x h.le)
  have rows (x : E) : Integrable (fun y => u y * k (x-y)) :=
    support.convolutionExists_right (lsmul ℝ ℝ) hu.locallyIntegrable kG.lip.continuous x
  have reg := smoothed hu kG rows
  refine (load.add reg.contDiffOn).congr ?_
  intro x hx
  change u x = b x + ∫ y, u y * k (x - y)
  have hu' := rows x
  have h : Integrable k := kG.lip.continuous.integrable_of_hasCompactSupport support
  have flip (y : E) : k (y - x) = k (x - y) := by rw [← neg_sub, even]
  have hk : Integrable (fun y => k (x - y)) := by
    simp_rw [← flip, sub_eq_add_neg]
    exact h.comp_add_right (-x)
  have mass : (∫ y, k (x - y)) = 1 := by
    simp_rw [← flip, sub_eq_add_neg]
    exact (integral_add_right_eq_self k (-x)).trans norm
  have id := eq x hx
  simp_rw [sub_mul, flip] at id
  rw [integral_sub (hk.const_mul _) hu', integral_const_mul, mass, mul_one] at id
  exact sub_eq_iff_eq_add.mp id

#print axioms interior_cutoff

end NonLocalLib.Application.N7Interior
