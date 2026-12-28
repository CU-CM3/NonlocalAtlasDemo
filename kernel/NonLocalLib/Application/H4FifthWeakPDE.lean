module

public import NonLocalLib.Application.H4FifthWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The weak generator identified by the spatial eigenfunction equation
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
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}
variable [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D] [CompactSpace D] {ν : Measure D}
    {h k : D → ℝ} {y : D → V}

namespace Data

variable (d : Data μ f)

def coeff (d : Data μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (t : ℝ) (z : D) :=
  avg P U μ d.nonneg (t,d.value z)

def first (d : Data μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (t : ℝ) (z : D) :=
  avg P U μ d.nonneg (t,d.field z)

omit [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D] [CompactSpace D] in
theorem coeff_cont (H : Stable P U β) (t : ℝ) : Continuous (d.coeff P U t) :=
  (avg_cont H d.nonneg).comp (continuous_const.prodMk d.value_cont)

omit [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D] [CompactSpace D] in
theorem first_cont (H : Stable P U β) (t : ℝ) : Continuous (d.first P U t) :=
  (avg_cont H d.nonneg).comp (continuous_const.prodMk d.field_cont)

omit [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D] [CompactSpace D] in
theorem coeff_at (H : Stable P U β) (t : ℝ) (n : ℕ) (z : D) :
    d.coeff P U t z n = relax P U (μ n) t * f n z :=
  expansion H d.nonneg (d.value z) t n

omit [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D] [CompactSpace D] in
theorem first_at (H : Stable P U β) (t : ℝ) (n : ℕ) (z : D) :
    d.first P U t z n = -μ n * (relax P U (μ n) t * f n z) :=
  (expansion H d.nonneg (d.field z) t n).trans (mul_left_comm _ _ _)

-- claim: H4-t3-6@1
/-- Transfer the weak eigenfunction equations to the full solution.
For an adjoint test k = L* h this gives the weak spatial equation
together with the actual, pointwise Caputo integral. -/
theorem weak_caputo (H : Stable P U β) (ht : 0 < t)
    (hh : Integrable h ν) (hk : Integrable k ν) (htest : EigenTest ν μ f h k) :
    (∫ z, k z * d.solution P U (t,z) ∂ν) =
      ∫ z, h z * conv (kernel β) (fun s => d.rate P U β (s,z)) t ∂ν := by
  have he (z : D) := (d.caputo H z ht).2
  simp_rw [he]
  exact weak_series hh hk (d.coeff_cont H t) (d.first_cont H t) htest
    (d.coeff_at H t) (d.first_at H t)

#print axioms weak_caputo

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
