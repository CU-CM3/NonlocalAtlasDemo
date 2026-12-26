module

public import NonLocalLib.Application.E5VelocityFlux
public import NonLocalLib.Application.E5PhysicalResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Theorems 2.3 and 5.4

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010),
pp. 6, 7 and 22. The strong formulation means that both terms are
functions and the equation holds almost everywhere. Its boundary flux
is tested by every compact tensor as in (2.6).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Velocity
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


open E5Physical E6Continue.Distribution
variable {W : ℝ → Dir E} {Q : ℝ → State E}

-- claim: E5-t2-3@1
/-- Theorem 2.3. A single L¹-valued distributional derivative on
positive time, with its primitive identity and almost-everywhere
differentiability in the L¹ norm. No sign condition is used. -/
theorem integrable_velocity (p : powers E) (hu : E5Physical.Weak p.val f U) :
    Derivative U (velocity U) ∧ ∀ t > (0:ℝ), Integrable (⇑(velocity U t)) volume :=
  ⟨derivative (positive p) hu.boundary,fun _ _ => L1.integrable_coeFn _⟩

-- claim: E5-t5-4@1
/-- Theorem 5.4. The same derivative represents the physical flux of
any weak energy extension almost everywhere. The estimate (5.7)
holds at every positive time for the chosen representative when
m ≠ 1. It bounds every classical L¹ derivative where it exists.
Classical differentiability at every time is not asserted. -/
theorem strong_solution (p : powers E) (hu : E5Physical.Weak p.val f U) :
    Derivative U (velocity U) ∧ Flux U p.val (velocity U) ∧
      (p.val ≠ 1 → ∀ t > (0:ℝ), ‖velocity U t‖ ≤ 2 * ‖f‖ / (|p.val-1| * t)) := by
  have hd := (integrable_velocity p hu).1
  exact ⟨hd,flux hu.time hd _,fun hn => estimate (positive p) hn hu.boundary⟩

#print axioms integrable_velocity
#print axioms strong_solution

end NonLocalLib.Application.E5Velocity
