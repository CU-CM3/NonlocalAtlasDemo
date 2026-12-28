module

public import NonLocalLib.Application.H4FifthKernelLimit
public import NonLocalLib.Application.H4FifthTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# From the deterministic kernel to the stopped solution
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

variable {y : C(D,ℝ)} (h : Input B φ μ g y)
    {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
    {X : Ξ × ℝ → D} {τ : Ξ → ℝ} {z : D}

/-- The deterministic kernel at one point, before averaging over
the clock. Its uniform series is the one stated after (2.4). -/
def Kernel (ν : Measure D) (μ : ℕ → ℝ) (φ : ℕ → C(D,ℝ)) (g : C(D,ℝ))
    (R : Measure Ξ) (X : Ξ × ℝ → D) (τ : Ξ → ℝ) (z : D) :=
  ∀ s > 0, ∃ k : C(D,ℝ), heat R X τ g s = (∫ w, k w * g w ∂ν) ∧
    TendstoUniformly (fun N w => ∑ n ∈ Finset.range N, exp (-μ n*s) * φ n z * φ n w)
      k atTop

include h

omit [IsProbabilityMeasure R] in
theorem kernel (hk : Kernel ν μ φ g R X τ z) :
    Data.HeatExpansion μ (contribution B φ g) z R X τ g := by
  intro s hs
  obtain ⟨k,he,hc⟩ := hk s hs
  have hl := kernel_integral (g:=g) (c:=fun n => exp (-μ n*s) * φ n z) h.modes hc
  let v := heatFlow μ h.data.nonneg s (h.data.value z)
  have hn : HasSum (fun n => exp (-μ n*s) * contribution B φ g n z) (total v) :=
    (total_series v).congr_fun fun n =>
      (component_nonneg h.data.nonneg (h.data.value z) hs.le n).symm
  rw [he,hn.tsum_eq]
  apply tendsto_nhds_unique hl
  refine hn.tendsto_sum_nat.congr' (Eventually.of_forall fun N => ?_)
  exact Finset.sum_congr rfl fun n _ => by rw [contribution]; ring

-- claim: H4-t3-6@1
/-- The inverse-time series equals the killed payoff starting from
the deterministic kernel expansion, before any fractional equation
has been imposed on that payoff. -/
theorem from_kernel (H : Stable P U β) (hk : Kernel ν μ φ g R X τ z)
    (hx : Measurable X) (hτ : Measurable τ) (ht : 0 < t) :
    h.data.solution P U (t,z) =
      ∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P :=
  h.data.stopped H (h.kernel hk) hx hτ g.continuous.measurable
    (fun w => g.norm_coe_le_norm w) ht

#print axioms from_kernel

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
