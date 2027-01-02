module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxExpectation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Appendix A for the sign and weight of the displayed graph operator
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

theorem exponents (hh : 0 < h) (d : ℕ) (p a r : ℝ) :
    h^d * (-(h^(p-1)) * (h*a-h^2*r)) =
      -(h^((d:ℝ)+p))*a + h^((d:ℝ)+p+1)*r := by
  have he : h^((d:ℝ)+p) = h^d * (h^(p-1) * h) := by
    rw [Real.rpow_add hh,Real.rpow_natCast,← Real.rpow_add_one hh.ne',sub_add_cancel]
  rw [Real.rpow_add_one hh.ne',he]
  ring

-- claim: G7-t8@2
/-- Corrected expectation for (66), with one radial weight and the printed
orientation. The bandwidth lies within the injectivity radius of the flat
chart. The fixed vertex term is exact, including vertices near the test point. -/
theorem graph_expansion (hz : ∀ i, MeasurePreserving (Z i) P μ)
    (hp : 3 ≤ p) (R : Radial Φ B) (hΦ : Continuous Φ) (o : Fin d)
    (hh : 0 < h) (ht : h ≤ 1/4) (h0 : 0 < L.f x 0)
    (hl : Lift L x U u) (hu : Cubic u h β) (hU : Continuous U) (O : Finset E) :
    constant Φ p o = (∫ z : Vec d, Φ ‖z‖ * |z o|^p) ∧
    ((∀ y ∈ O, y ≠ x → 2*h ≤ dist x y) → fixed Φ U p h x O = 0) ∧
    ∃ r : ℝ, |r| ≤ bound Φ d p β F ∧ ∀ n : ℕ,
      ∫ ω, graph Φ U p h x O Z n ω ∂P = fixed Φ U p h x O -
        n * h^((d:ℝ)+p) * main Φ p o (L.f x) u + n * h^((d:ℝ)+p+1) * r := by
  obtain ⟨r,hr,he⟩ := remainder hp R o hh (by linarith) (L.density x h hh) h0 hu
  refine ⟨moment_formula R p o,fun hO => zero_fixed hh R O hO p U,r,hr,fun n => ?_⟩
  rw [mean hz R hΦ hp hh ht hl hu.smooth.continuous hU O n,he,exponents hh]
  ring

#print axioms graph_expansion

end NonLocalLib.Application.G7.Flux
