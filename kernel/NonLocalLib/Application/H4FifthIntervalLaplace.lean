module

public import NonLocalLib.Application.H4FifthIntervalPDE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The Laplacian on an interval with infinitely many modes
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
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {f : ℕ → Icc a b → ℝ}

namespace Expansion

variable (d : Expansion a b (fun _ => 1) μ f)

-- claim: H4-t3-1@1
/-- The classical interval PDE in (3.1). The space derivative here is
the second ordinary derivative of the full series. -/
theorem laplacian (H : Stable P U β) :
    let u := d.solution P U
    let g := d.rate P U β
    (∀ z, u 0 z = ∑' n, f n (d.view z)) ∧
    (∀ t, u t a = 0 ∧ u t b = 0) ∧
    ∀ t > 0, ∀ z ∈ Ioo a b,
      HasDerivAt (fun s => u s z) (g t z) t ∧
      IntervalIntegrable (fun r => kernel β r • g (t-r) z) volume 0 t ∧
      HasDerivAt (deriv (u t)) (conv (kernel β) (fun r => g r z) t) z := by
  obtain ⟨h₀,hb,hc,h⟩ := d.fractional H
  refine ⟨h₀,hb,fun t ht z hz => ?_⟩
  obtain ⟨hd,hi,he⟩ := h t ht z hz
  refine ⟨hd,hi,?_⟩
  rw [he,d.once H t hz]
  exact (hc t).laplacian hz

-- claim: H4-t4-1@1
/-- Equation (4.1) with the fourth ordinary spatial derivative of
the full infinite series and both continuous Dirichlet traces. -/
theorem biharmonic (H : Stable P U (1/2)) :
    let u := d.solution P U
    let v := d.applied P U
    (∀ z, u 0 z = ∑' n, f n (d.view z)) ∧
    (∀ t, (u t a = 0 ∧ v t a = 0) ∧ (u t b = 0 ∧ v t b = 0)) ∧
    (∀ t, ∀ z ∈ Ioo a b, deriv (deriv (u t)) z = v t z) ∧
    ∀ t > 0, ∀ z ∈ Ioo a b, HasDerivAt (fun s => u s z)
      ((1/√(π*t))*deriv (deriv (u 0)) z + deriv (deriv (deriv (deriv (u t)))) z) t := by
  obtain ⟨h₀,hb,_,h⟩ := d.fourth H
  refine ⟨h₀,hb,fun t z hz => ((d.first_classical H t).laplacian hz).deriv,?_⟩
  simpa only [laplace_eq] using h

#print axioms laplacian
#print axioms biharmonic

end Expansion
end Interval

end NonLocalLib.Application.H4.Fifth
