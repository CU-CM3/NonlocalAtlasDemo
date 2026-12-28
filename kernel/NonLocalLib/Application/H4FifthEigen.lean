module

public import NonLocalLib.Application.H4FifthDomain
public import NonLocalLib.Application.H4FifthSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Component expansion under the inverse clock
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
variable {μ : ℕ → ℝ} {a b : ℕ → ℝ}

def relax (P : Measure Ω) (U : Ω → ℝ → ℝ) (c t : ℝ) :=
  ∫ ω, exp (-c*inverse (U ω) t) ∂P

theorem expansion (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (x : V) (t : ℝ) (n : ℕ) :
    mix P U (orbit (heatFlow μ hμ) x) t n = relax P U (μ n) t * x n := by
  have h := (proj n).integral_comp_comm (slice_int H.clock ((action hμ).curve x) t)
  change proj n (mix P U (orbit (heatFlow μ hμ) x) t) = _
  rw [mix,← h,relax,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    component_nonneg hμ x ((H.clock.paths ω).inverse_nonneg t) n)

theorem summed (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (x : V) (t : ℝ) :
    HasSum (fun n => relax P U (μ n) t * x n)
      (total (mix P U (orbit (heatFlow μ hμ) x) t)) := by
  simpa only [expansion H hμ x t] using total_series (mix P U (orbit (heatFlow μ hμ) x) t)

theorem squared (H : Stable P U (1/2)) (hμ : ∀ n, 0 ≤ μ n) (x y : V)
    (he : ∀ n, y n = -μ n * x n) (ht : 0 < t) :
    let u := mix P U (orbit (heatFlow μ hμ) x)
    ∃ w : V, (∀ n, w n = μ n ^ 2 * (relax P U (μ n) t * x n)) ∧
      HasDerivAt u ((1 / Real.sqrt (Real.pi*t)) • y + w) t := by
  have h := H.fourth_order (action hμ) ((generator hμ x y).mpr he)
  obtain ⟨hu,w,hw,hd⟩ := h.2.2.2.2 t ht
  refine ⟨w,fun n => ?_,hd⟩
  rw [(generator hμ _ _).mp hw n,(generator hμ _ _).mp hu n,expansion H hμ x t n]
  ring

#print axioms squared

end Modes

end NonLocalLib.Application.H4.Fifth
