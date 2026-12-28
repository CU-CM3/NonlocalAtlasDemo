module

public import NonLocalLib.Application.H4FifthSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The two spatial integration identities for the fourth-order problem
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

-- claim: H4-t4-4@1
/-- With k = L* h in the spatial weak eigenfunction equations,
both weak differentiations follow for every positive time.
The second weak derivative yields the exact ordinary time equation. -/
theorem weak_fourth (H : Stable P U (1/2)) (ht : 0 < t)
    (hh : Integrable h ν) (hk : Integrable k ν) (htest : EigenTest ν μ f h k) :
    (∫ z, k z * d.solution P U (t,z) ∂ν) = (∫ z, h z * d.applied P U (t,z) ∂ν) ∧
    (∫ z, k z * d.applied P U (t,z) ∂ν) = (∫ z, h z * d.twice P U (t,z) ∂ν) ∧
    ∀ z, HasDerivAt (fun s => d.solution P U (s,z))
      ((1/√(π*t)) * d.applied P U (0,z) + d.twice P U (t,z)) t := by
  refine ⟨weak_series hh hk (d.coeff_cont H t) (d.first_cont H t) htest
    (d.coeff_at H t) (d.first_at H t),?_,fun z => ((d.fourth_regularity H).2.2.2.2.2 t ht z).2.2⟩
  simp_rw [← d.total_second P U t]
  apply weak_series hh hk (d.first_cont H t) (d.second_cont H t) htest
    (c:=fun n => -μ n*relax P U (μ n) t)
  · intro n z
    rw [d.first_at H t n z,mul_assoc]
  intro n z
  rw [d.second_at H ht n z,mul_assoc (-μ n) (relax _ _ _ _)]

#print axioms weak_fourth

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
