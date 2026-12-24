module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# N7 · Interior regularity from the nonlocal equation
-/

public section

namespace NonLocalLib.Application.N7Interior

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution

-- claim: N7-result-2@2
/-- Theorem 2.2, (2.4)–(2.7), pp. 4–5, with a stronger kernel
hypothesis. Derive the convolution identity from the pointwise
normalized integral equation, then differentiate the kernel, without
assuming differentiability of the solution. The compactly supported
even kernel after extension by zero is required to be globally C¹.
Vanishing of a radial profile at its cutoff alone does not supply
this extra regularity. The solution denotes its L² zero extension. -/
theorem interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u b k : E → ℝ} {δ : ℝ} (hu : MemLp u 2 volume)
    (cut : ∀ x, δ ≤ ‖x‖ → k x = 0) (even : ∀ x, k (-x) = k x)
    (norm : (∫ x, k x) = 1) (smooth : ContDiff ℝ 1 k) (load : ContDiffOn ℝ 1 b Ω)
    (eq : ∀ x ∈ Ω, (∫ y, (u x - u y) * k (y - x)) = b x) :
    ContDiffOn ℝ 1 u Ω := by
  have support : HasCompactSupport k := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) δ)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (cut x h.le)
  have localU := hu.locallyIntegrable (by norm_num)
  have reg := support.contDiff_convolution_right (lsmul ℝ ℝ) localU smooth
  refine (load.add reg.contDiffOn).congr ?_
  intro x hx
  change u x = b x + ∫ y, u y * k (x - y)
  have hu' : Integrable (fun y => u y * k (x - y)) :=
    support.convolutionExists_right (lsmul ℝ ℝ) localU smooth.continuous x
  have h : Integrable k := smooth.continuous.integrable_of_hasCompactSupport support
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

#print axioms interior

end NonLocalLib.Application.N7Interior
