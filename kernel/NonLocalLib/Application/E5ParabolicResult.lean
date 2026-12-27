module

public import NonLocalLib.Application.E5ParabolicGeneral
public import NonLocalLib.Application.E5CompanionResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The completed Atlas revision of E5 Theorem 2.6
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Mild E6MildTests E6StepMoment E5Tests E6Continue E6Continue.Companion
open E5Physical E5Harmonic Spectral E6TimePairing E5Velocity E5SmoothingEuler
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

-- claim: E5-t2-6@2
/-- Atlas revision, arXiv:1001.2383v1, p. 7. Integrable signed data have
a unique energy trajectory, a mass-preserving ordered contraction
semigroup, strong equation and smoothing (2.7), also pointwise on a
representative. For nonnegative data this same representative is
Hölder continuous on every positive-time strip. Strict positivity
requires nonzero initial mass, including in the linear case. -/
theorem theorem26 (p : powers E) :
    (∀ f : State E, evolve p 0 f = f) ∧
      (∀ s t f, evolve p (s+t) f = evolve p s (evolve p t f)) ∧
      (∀ t, Monotone (evolve p t)) ∧ (∀ t, LipschitzWith 1 (evolve p t)) ∧
      ∃ C > (0:ℝ), ∃ α ∈ Ioo (0:ℝ) 1, ∀ f : State E,
        let U := fun t => evolve p t f
        let H := fun t : ℝ≥0 =>
          C * (t:ℝ)^(-gamma E p.val) * ‖f‖ ^ (gamma E p.val/(finrank ℝ E:ℝ))
        Trajectory p.val f U ∧ (∀ V, Trajectory p.val f V → V = U) ∧
        Derivative U (velocity U) ∧ Flux U p.val (velocity U) ∧
        (∀ t > (0:ℝ≥0), (∫ x, U t x) = (∫ x, f x) ∧
          eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal (H t)) ∧
        Representative volume f U α H := by
  obtain ⟨h₀,ha,ho,hl,C,hC,h⟩ := E5Companion.signed_26 E p
  have hc := coefficient_pos (E:=E) oneOrder
  have hm := E5Harmonic.positive p
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder hc hm
  have hf := of_boundedFlow hm hc hT
  obtain ⟨Z⟩ := constants (volume : Measure E) hc hm
  refine ⟨h₀,ha,ho,hl,C,hC,Z.rate,Z.rate_mem,?_⟩
  intro f
  obtain ⟨hu,hq,hd,hv,hs⟩ := h f
  refine ⟨hu,hq,hd,hv,hs,hf.regular Z
    (fun t => hu.weak.boundary.identify hm hT t) (fun t ht => (hs t ht).1)
    ?_ (fun t ht => (hs t ht).2)⟩
  intro t ht
  positivity

#print axioms theorem26

end NonLocalLib.Application.E5Parabolic
