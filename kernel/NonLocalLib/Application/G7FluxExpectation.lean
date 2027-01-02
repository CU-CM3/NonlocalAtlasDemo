module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxChart
public import NonLocalLib.Application.G7FluxRemainder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Sample expectation with an exact fixed vertex contribution
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

open NonLocalLib.Application.G7Flat

variable {d : ℕ} {Φ : ℝ → ℝ} {B p F h β : ℝ} {u : Vec d → ℝ}
    {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {L : Flat d μ F} {x : E} {U : E → ℝ}
    {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}

def fixed (Φ : ℝ → ℝ) (U : E → ℝ) (p h : ℝ) (x : E) (O : Finset E) :=
  ∑ y ∈ O, Increment.term Φ U p h x y

def graph (Φ : ℝ → ℝ) (U : E → ℝ) (p h : ℝ) (x : E) (O : Finset E)
    (Z : ℕ → X → E) (n : ℕ) (ω : X) :=
  fixed Φ U p h x O + Increment.operator (fun i => Z i ω) n Φ U p h x

theorem mean (hz : ∀ i, MeasurePreserving (Z i) P μ) (R : Radial Φ B)
    (hΦ : Continuous Φ) (hp : 3 ≤ p) (hh : 0 < h) (ht : h ≤ 1/4)
    (hl : Lift L x U u) (hu : Continuous u) (hU : Continuous U) (O : Finset E) (n : ℕ) :
    (∫ ω, graph Φ U p h x O Z n ω ∂P) = fixed Φ U p h x O +
      n * (h^d * (-(h^(p-1)) * ∫ z, scaled p h (L.f x) u z ∂κ d Φ)) := by
  have hi := Increment.compact_integrable (μ:=μ) hΦ hU hp h x
  have hj (i : ℕ) (_ : i ∈ Finset.range n) :
      Integrable (fun ω => Increment.term Φ U p h x (Z i ω)) P :=
    (hz i).integrable_comp_of_integrable hi
  have hg : Integrable (fun ω => Increment.operator (fun i => Z i ω) n Φ U p h x) P :=
    integrable_finsetSum _ hj
  unfold graph
  rw [integral_add (integrable_const _) hg,Increment.expectation hz hi n,
    chart_sum R hp hh ht hl hu]
  simp

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace E] in
theorem zero_fixed (hh : 0 < h) (R : Radial Φ B) (O : Finset E)
    (hO : ∀ y ∈ O, y ≠ x → 2*h ≤ dist x y) (p : ℝ) (U : E → ℝ) :
    fixed Φ U p h x O = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  by_cases he : y = x
  · simp [Increment.term,he]
  simp [Increment.term,R.cutoff _ ((le_div_iff₀ hh).mpr (hO y hy he))]

end NonLocalLib.Application.G7.Flux
