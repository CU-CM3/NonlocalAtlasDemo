module

public import NonLocalLib.Application.H4FifthHeatDomain
public import NonLocalLib.Application.H4FifthRelaxBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Spatial L² decay by the first eigenmode
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}
variable {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {y : C(D,ℝ)}

namespace Input

variable [SecondCountableTopology D] (h : Input B φ μ g y)

-- claim: H4-t3-1@1
/-- Step 3 on p. 990, using the actual L² norm, a spectral lower
bound and the transform of the inverse clock at that bound. -/
theorem decay (H : Stable P U β) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ n, c ≤ μ n)
    (t : ℝ) :
    ‖embed ν ((h.wave H).state t)‖ ≤ relax P U c t * ‖embed ν g‖ := by
  have he (n : ℕ) : relax P U (μ n) t ≤ relax P U c t := by
    apply integral_mono (relax_int H (h.data.nonneg n) t) (relax_int H hc t)
    intro ω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hb n))
      ((H.clock.paths ω).inverse_nonneg t))
  have hl : ‖B.repr (embed ν ((h.wave H).state t))‖ ≤
      ‖relax P U c t • B.repr (embed ν g)‖ := by
    apply lp.norm_mono (by simp)
    intro n
    change ‖B.repr (ContinuousMap.toLp 2 ν ℝ ((h.wave H).state t)) n‖ ≤
      ‖relax P U c t * B.repr (ContinuousMap.toLp 2 ν ℝ g) n‖
    rw [← coefficient_repr,← coefficient_repr,h.state_test H t n,norm_mul,norm_mul,
      Real.norm_of_nonneg (relax_pos _ _),Real.norm_of_nonneg (relax_pos _ _)]
    exact mul_le_mul_of_nonneg_right (he n) (norm_nonneg _)
  rwa [norm_smul,Real.norm_of_nonneg (relax_pos _ _),B.repr.norm_map,B.repr.norm_map] at hl

-- claim: H4-t3-6@1
/-- The last step on p. 998, with an explicit rational upper bound
following from the Laplace transform of the relaxation factor. -/
theorem decay_bound (H : Stable P U β) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ n, c ≤ μ n)
    (ht : 0 < t) :
    ‖embed ν ((h.wave H).state t)‖ ≤ exp 1 / (1+c*t^β) * ‖embed ν g‖ :=
  (h.decay H hc hb t).trans (mul_le_mul_of_nonneg_right (relax_bound H hc ht) (norm_nonneg _))

#print axioms decay
#print axioms decay_bound

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
