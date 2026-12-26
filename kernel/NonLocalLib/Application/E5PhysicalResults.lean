module

public import NonLocalLib.Application.E5PhysicalWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The four trace results in physical variables

For compact tensors Dirichlet pairings are unchanged under the
coordinate isometry. All hypotheses here refer to physical fields.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Physical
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


-- claim: E5-t2-5@1
/-- Positive-part contraction for the boundary traces of two weak solutions
at arbitrary ordered times, including the initial time. -/
theorem physical_comparison (hm : 0 < m) (hu : Weak m f U) (hv : Weak m g V)
    {s t : ℝ≥0} (hst : s < t) :
    ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (U s - V s)‖ :=
  comparison hm hu.boundary hv.boundary hst

-- claim: E5-t5-1@1
/-- The boundary value of the weak solution preserves the initial integral
at every positive time in the mass-conserving power range. -/
theorem physical_mass (p : powers E) (hu : Weak p.val f U) {t : ℝ≥0} (ht : 0 < t) :
    (∫ x, U t x) = ∫ x, f x := mass p hu.boundary ht

open E5SmoothingEuler

-- claim: E5-t2-4@1
/-- The L¹ to L∞ smoothing estimate for weak solutions with bounded data.
The constant is independent of the datum, solution and positive time. -/
theorem physical_smoothing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (p : powers E) :
    ∃ C > (0:ℝ), ∀ f : State E, MemLp (⇑f) ⊤ volume →
      ∀ U, Weak p.val f U → ∀ t > (0:ℝ≥0),
        eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal
          (C * (t:ℝ)^(-gamma E p.val) * ‖f‖ ^ (gamma E p.val/(finrank ℝ E:ℝ))) := by
  obtain ⟨C,hC,h⟩ := smoothing_bound E p
  exact ⟨C,hC,fun f hf U hu => h f hf U hu.boundary⟩

-- claim: E5-t7-1@1
/-- Continuous dependence of the entire boundary path on the power and
initial state, with uniqueness among the specified weak solutions. -/
theorem physical_continuity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (t : ℝ≥0) :
    Continuous (segment E t) ∧ ∀ z : powers E × State E,
      Weak z.1.val z.2 (trajectory E z) ∧
      (∀ U, Weak z.1.val z.2 U → U = ⇑(trajectory E z)) ∧
      (∀ s : ↥(Icc 0 t), segment E t z s = trajectory E z s.val) := by
  obtain ⟨hc,h⟩ := continuous_dependence E t
  exact ⟨hc,fun z => ⟨weak_of_boundary (h z).1,
    fun _ hu => (h z).2.1 _ hu.boundary,(h z).2.2⟩⟩

#print axioms weak_iff
#print axioms physical_comparison
#print axioms physical_mass
#print axioms physical_smoothing
#print axioms physical_continuity

end NonLocalLib.Application.E5Physical
