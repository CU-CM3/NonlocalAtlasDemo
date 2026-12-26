module

public import NonLocalLib.Application.E5CompanionSmoothing
public import NonLocalLib.Application.E5VelocityResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Order-preserving contractions and the strong equation on the entire L¹ domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Companion
open E5Physical E5Harmonic Spectral Module E6TimePairing
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b τ : ℝ} {p : powers E} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder} {Φ : ℝ × (E × ℝ) → ℝ}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open E5Velocity

def evolve (p : powers E) (t : ℝ≥0) (f : State E) : State E := trajectory E (p,f) t

theorem generated (p : powers E) (f : State E) :
    Trajectory p.val f (fun t => evolve p t f) :=
  trajectory_of_fourier p (trajectory_strong p f).toFourierWeak

theorem semigroup (p : powers E) :
    (∀ f : State E, evolve p 0 f = f) ∧
      (∀ s t f, evolve p (s+t) f = evolve p s (evolve p t f)) ∧
      (∀ t, Monotone (evolve p t)) ∧ (∀ t, LipschitzWith 1 (evolve p t)) := by
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder
    (coefficient_pos (E := E) oneOrder) (positive p)
  have he : evolve p = T.evolve := funext fun t => funext fun f =>
    (generated p f).weak.boundary.identify (positive p) hT t
  rw [he]
  exact ⟨T.zero,T.add,T.ordered_map,T.lipschitz⟩

theorem strong (p : powers E) (f : State E) :
    Derivative (fun t => evolve p t f) (velocity (fun t => evolve p t f)) ∧
      Flux (fun t => evolve p t f) p.val (velocity (fun t => evolve p t f)) :=
  ⟨(strong_solution p (generated p f).weak).1,(strong_solution p (generated p f).weak).2.1⟩

#print axioms semigroup
#print axioms generated
#print axioms strong

end Companion

end NonLocalLib.Application.E6Continue
