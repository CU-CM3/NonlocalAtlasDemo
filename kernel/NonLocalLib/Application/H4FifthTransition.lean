module

public import NonLocalLib.Application.H4FifthCoefficients
public import NonLocalLib.Application.H4FifthSpectralKilled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Deriving the deterministic heat series from its Fourier coefficients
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

namespace Input

variable [SecondCountableTopology D] {y : C(D,ℝ)}
    (h : Input B φ μ g y)

def thermal (h : Input B φ μ g y) (r : ℝ) : C(D,ℝ) :=
  ⟨fun z => total (heatFlow μ h.data.nonneg r (h.data.value z)),
    total.continuous.comp ((heatFlow μ h.data.nonneg r).continuous.comp h.data.value_cont)⟩

theorem thermal_test {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    coefficient B n (h.thermal r) = exp (-μ n*r) * coefficient B n g := by
  apply h.modes.series_test n ((heatFlow μ h.data.nonneg r).continuous.comp h.data.value_cont)
    (fun _ => rfl) (c:=fun n => exp (-μ n*r) * coefficient B n g)
  intro m z
  change heatFlow μ h.data.nonneg r (h.data.value z) m = _
  rw [component_nonneg h.data.nonneg _ hr]
  exact (mul_assoc _ _ _).symm

include h in
theorem transition [ν.IsOpenPosMeasure] {r : ℝ} (hr : 0 < r) (k : C(D,ℝ))
    (hk : ∀ n, coefficient B n k = exp (-μ n*r) * coefficient B n g) (z : D) :
    k z = ∑' n, exp (-μ n*r) * contribution B φ g n z := by
  have he : k = h.thermal r := by
    apply complete B
    intro n
    rw [hk n,h.thermal_test hr.le n]
  rw [he]
  change total (heatFlow μ h.data.nonneg r (h.data.value z)) = _
  rw [← (total_series _).tsum_eq]
  exact tsum_congr (component_nonneg h.data.nonneg (h.data.value z) hr.le)

#print axioms transition

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
