module

public import NonLocalLib.Application.H4FifthDirichletHeat
public import NonLocalLib.Application.H4FifthPayoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Spatial initial data in the actual L² generator domain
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

/-- Continuous representatives as elements of the spatial Hilbert space. -/
abbrev embed (ν : Measure D) [IsFiniteMeasure ν] : C(D,ℝ) →L[ℝ] Lp ℝ 2 ν :=
  ContinuousMap.toLp 2 ν ℝ

/-- Initial data with the actual strong derivative of the deterministic
Dirichlet heat orbit and the uniform absolute series of the derivative. -/
structure HeatData (T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν))
    (φ : ℕ → C(D,ℝ)) (μ : ℕ → ℝ) (g y : C(D,ℝ)) : Prop where
  heat : Dirichlet T B μ
  modes : Represents B φ
  gap : ∃ c > 0, ∀ n, c ≤ μ n
  initial : graph T (embed ν g) (embed ν y)
  absolute : ∃ A : D → ℝ, TendstoUniformly
    (fun k z => ∑ n ∈ Finset.range k, |coefficient B n y * φ n z|) A atTop

namespace HeatData

variable (k : HeatData T B φ μ g y)
include k

-- claim: H4-t3-1@1
/-- The initial coefficient relation follows from membership in
the strong L² generator domain of the ordinary heat semigroup. -/
theorem input : Input B φ μ g y :=
  ⟨k.modes,k.gap,k.heat.strong.mp k.initial,k.absolute⟩

theorem spatial (x v : C(D,ℝ)) :
    graph T (embed ν x) (embed ν v) ↔
      ∀ n, coefficient B n v = -μ n * coefficient B n x :=
  k.heat.strong

theorem transition {r : ℝ} (hr : 0 ≤ r) (x : C(D,ℝ))
    (hx : embed ν x = T r (embed ν g)) (n : ℕ) :
    coefficient B n x = exp (-μ n*r) * coefficient B n g := by
  change innerSL ℝ (B n) (embed ν x) = _
  rw [hx]
  exact k.heat.diagonal.eigen r hr n (embed ν g)

#print axioms input
#print axioms spatial

end HeatData
end Unique

end NonLocalLib.Application.H4.Fifth
