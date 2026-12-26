module

public import NonLocalLib.Application.E5CompanionSemigroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Continuity of the energy trajectory and the signed-data part of Theorem 2.6
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Companion
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E6Continue E6Continue.Companion
open E5Physical E5Harmonic Spectral Module E6TimePairing
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b τ : ℝ} {p : powers E} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder} {Φ : ℝ × (E × ℝ) → ℝ}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open E5Velocity E5SmoothingEuler

variable (E)

-- claim: E5-t7-1@1
/-- Theorem 7.1, PDF p. 28. The segment is the restriction of the
unique L¹-continuous boundary trajectory. The constructed harmonic
extension has finite energy on each entire positive half-line and it
satisfies (2.2) for every compact C¹ positive-time test. -/
theorem original_71 (t : ℝ≥0) :
    Continuous (segment E t) ∧ ∀ z : powers E × State E,
      Trajectory z.1.val z.2 (trajectory E z) ∧
      (∀ U, E5Physical.Weak z.1.val z.2 U → U = ⇑(trajectory E z)) ∧
      (∀ s : ↥(Icc 0 t), segment E t z s = trajectory E z s.val) := by
  obtain ⟨hc,h⟩ := physical_continuity E t
  exact ⟨hc,fun z => ⟨(trajectory_iff z.1).mpr (h z).1,(h z).2⟩⟩

-- claim: E5-t2-6@2
/-- Theorem 2.6, PDF p. 7, signed data. This proves the trajectory,
contraction, order, smoothing, mass and strong equation assertions.
Pointwise positivity and Hölder regularity are separate questions.
The extension is represented by its physical Dirichlet gradient. -/
theorem signed_26 (p : powers E) :
    (∀ f : State E, evolve p 0 f = f) ∧
      (∀ s t f, evolve p (s+t) f = evolve p s (evolve p t f)) ∧
      (∀ t, Monotone (evolve p t)) ∧ (∀ t, LipschitzWith 1 (evolve p t)) ∧
      ∃ C > (0:ℝ), ∀ f : State E, let U := fun t => evolve p t f
        Trajectory p.val f U ∧ (∀ V, Trajectory p.val f V → V = U) ∧
        Derivative U (velocity U) ∧ Flux U p.val (velocity U) ∧
        ∀ t > (0:ℝ≥0), (∫ x, U t x) = (∫ x, f x) ∧
          eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal
            (C * (t:ℝ)^(-gamma E p.val) * ‖f‖ ^ (gamma E p.val/(finrank ℝ E:ℝ))) := by
  obtain ⟨h₀,ha,ho,hl⟩ := semigroup p
  obtain ⟨C,hC,hs⟩ := E6Continue.Companion.smoothing E p
  refine ⟨h₀,ha,ho,hl,C,hC,?_⟩
  intro f
  obtain ⟨hd,hq⟩ := strong p f
  have hu := generated p f
  exact ⟨hu,fun _ hv => hv.weak.boundary.path,hd,hq,
    fun t ht => ⟨physical_mass p hu.weak ht,hs f _ hu t ht⟩⟩

#print axioms original_71
#print axioms signed_26

end NonLocalLib.Application.E5Companion
