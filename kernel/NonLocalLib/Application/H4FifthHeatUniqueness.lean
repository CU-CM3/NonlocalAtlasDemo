module

public import NonLocalLib.Application.H4FifthHeatSquare
public import NonLocalLib.Application.H4FifthInteriorFourth
public import NonLocalLib.Application.H4FifthInteriorProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Spatial L² solutions need no time derivative on the boundary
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
variable [SecondCountableTopology D] [ν.IsOpenPosMeasure]
    {Ξ W : Type*} [MeasurableSpace Ξ] [MeasurableSpace W]
    {R : Measure Ξ} [IsProbabilityMeasure R] {Q : Measure W} [IsProbabilityMeasure Q]
    {X : Ξ × ℝ → D} {τ : Ξ → ℝ} {Y : W → ℝ} {z : D}

omit [SecondCountableTopology D] [ν.IsOpenPosMeasure] in
theorem Represents.measurement (b : Represents B φ)
    (n : ℕ) (a : Lp ℝ 2 ν) (v : D → ℝ) (ha : ∀ᵐ z ∂ν, a z = v z) :
    ⟪B n,a⟫ = ∫ z, φ n z * v z ∂ν := by
  rw [← b n,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν (φ n),ha] with z hz hv
  rw [hz,hv,Real.inner_apply]

namespace HeatData

variable (k : HeatData T B φ μ g y)

-- claim: H4-t3-1@1
/-- Uniqueness for the spatial generator in arbitrary dimension.
The operator applied to the competing state is only represented
almost everywhere, and the time derivative is an interior datum. -/
theorem unique_fractional (H : Stable P U β) (q : Interior ν β u d)
    (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x : C(D,ℝ), ∃ v : Lp ℝ 2 ν,
      (∀ z, x z = u (r,z)) ∧ graph T (embed ν x) v ∧
      ∀ᵐ z ∂ν, v z = conv (kernel β) (fun w => d (w,z)) r)
    (ht : 0 < t) (z : D) : u (t,z) = k.input.data.solution P U (t,z) := by
  refine k.input.interior_unique H q hz ?_ ht z
  intro n r hr
  obtain ⟨x,v,hx,hg,hv⟩ := he r hr
  have hh : ⟪B n,v⟫ = -μ n * coefficient B n x := k.heat.strong.mp hg n
  rw [k.modes.measurement n v _ hv,k.modes.integral] at hh
  simp_rw [hx] at hh
  exact hh

-- claim: H4-t4-4@1
/-- For (4.14) a competing solution in the strong squared-generator
domain agrees pointwise with the constructed solution. Neither of
the two spatial graph values needs a continuous representative. -/
theorem unique_fourth (H : Stable P U (1/2)) (q : Interior ν (1/2) u d)
    (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x : C(D,ℝ), ∃ v w : Lp ℝ 2 ν,
      (∀ z, x z = u (r,z)) ∧ graph T (embed ν x) v ∧ graph T v w ∧
      ∀ᵐ z ∂ν, w z = d (r,z)-(1/√(π*r))*y z)
    (ht : 0 < t) (z : D) : u (t,z) = k.input.data.solution P U (t,z) := by
  refine k.input.interior_fourth H q hz ?_ ht z
  intro n r hr
  obtain ⟨x,v,w,hx,hg,hj,hw⟩ := he r hr
  have hh : ⟪B n,v⟫ = -μ n * coefficient B n x := k.heat.strong.mp hg n
  have hi := k.heat.strong.mp hj n
  have hd := q.product_deriv (φ n) hr
  have hy : Integrable (fun z => (1/√(π*r)) * (φ n z * y z)) ν :=
    (continuous_const.mul ((φ n).continuous.mul y.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : (fun z => φ n z * (d (r,z)-(1/√(π*r))*y z)) =
      (fun z => φ n z * d (r,z) - (1/√(π*r))*(φ n z*y z)) := by
    funext a
    ring
  rw [k.modes.measurement n w _ hw,heq,integral_sub hd hy,integral_const_mul,
    hh,k.modes.integral] at hi
  simp_rw [hx] at hi
  linarith

#print axioms unique_fractional
#print axioms unique_fourth

end HeatData
end Unique

end NonLocalLib.Application.H4.Fifth
