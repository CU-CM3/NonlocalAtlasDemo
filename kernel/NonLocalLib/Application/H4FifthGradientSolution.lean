module

public import NonLocalLib.Application.H4FifthGradientLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# First boundary derivatives in the fractional and fourth-order problems
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} [CompactSpace K] {μ : ℕ → ℝ}
  {φ : ℕ → E → ℝ} {G : ℕ → E → (E →L[ℝ] ℝ)}
  {x y : K → V} {c : ℕ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β t : ℝ} {f : ℕ → K → ℝ}

namespace Estimate

variable (h : Estimate K μ φ G) (d : Data μ f)

include h

-- claim: H4-t3-6@1
/-- The finite elliptic bound gives C¹ regularity of the full
series at any fixed time, with a continuous boundary derivative. -/
theorem state (H : Stable P U β) (hf : ∀ n z, f n z = c n * φ n z.val) (r : ℝ) :
    BoundaryC1 K (fun z => d.solution P U (r,z)) := by
  refine h.limit (x:=d.coeff P U r) (d.coeff_cont H r) (d.first_cont H r)
    (c:=fun n => relax P U (μ n) r * c n) ?_ ?_
  · intro n z
    rw [d.coeff_at H,hf,mul_assoc]
  intro n z
  rw [d.first_at H,hf,mul_assoc (relax _ _ _ _)]

-- claim: H4-t4-4@1
/-- At half order the finite estimate can be applied twice. The
series for Lu has a genuine interior gradient extending continuously
to the closure, without an initial series assumption on L²g. -/
theorem applied (H : Stable P U (1/2)) (hf : ∀ n z, f n z = c n * φ n z.val)
    (ht : 0 < t) :
    BoundaryC1 K (fun z => d.applied P U (t,z)) := by
  refine h.limit (x:=d.first P U t) (d.first_cont H t) (d.second_cont H t)
    (c:=fun n => -μ n * (relax P U (μ n) t * c n)) ?_ ?_
  · intro n z
    rw [d.first_at H,hf]
    ring
  intro n z
  rw [d.second_at H ht,hf]
  ring

#print axioms state
#print axioms applied

end Estimate
end Spatial

end NonLocalLib.Application.H4.Fifth
