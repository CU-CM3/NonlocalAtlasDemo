module

public import NonLocalLib.Application.E5RawContinuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The regularity statements on the original energy class

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010),
Definitions 2.1–2.2 and Theorems 2.3, 2.4 and 5.4. The derivative is
a function in the sense of distributions, with an L¹-valued primitive,
and the boundary equation holds almost everywhere as on p. 6.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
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


open E5Physical E5Velocity E6Continue.Distribution E6Continue.Density
variable {P Q : ℝ → Energy (bond E 1)} {W : ℝ → Dir E} {t : ℝ}

/-- The continuous representative, with every original physical
extension still satisfying the separated tests. -/
def Realizes (m : ℝ) (f : State E) (U V : ℝ≥0 → State E) :=
  E5Physical.Weak m f V ∧ Agrees U V ∧ ∀ W, RawEquations m U W → Equations m V W

theorem realizes (hm : 0 < m) (hf : MemLp (⇑f) ⊤ volume)
    (h : EnergyTrace m f U) :
    ∃! V, Realizes m f U V := by
  obtain ⟨V,⟨hv,he⟩,hu⟩ := representative hm hf h
  exact ⟨V,⟨hv,he,fun _ => transfer he⟩,fun R hR => hu R ⟨hR.1,hR.2.1⟩⟩

-- claim: E5-t2-3@1
/-- Theorem 2.3, p. 6. The proof also works for signed data. -/
theorem energy_derivative (p : powers E) (hf : MemLp (⇑f) ⊤ volume)
    (h : EnergyTrace p.val f U) :
    ∃ V, Realizes p.val f U V ∧ Derivative V (velocity V) ∧
      ∀ t > (0:ℝ), Integrable (⇑(velocity V t)) volume := by
  obtain ⟨V,hV,_⟩ := realizes (positive p) hf h
  exact ⟨V,hV,integrable_velocity p hV.1⟩

-- claim: E5-t5-4@1
/-- Theorem 5.4, p. 22. Strong boundary equation (2.6) and estimate
(5.7) at each positive time for the distributional derivative's
representative. The equation and classical L¹ derivative are asserted
almost everywhere, as in the definition of strong solution. -/
theorem energy_strong (p : powers E) (hf : MemLp (⇑f) ⊤ volume)
    (h : EnergyTrace p.val f U) :
    ∃ V, Realizes p.val f U V ∧ Derivative V (velocity V) ∧ Flux V p.val (velocity V) ∧
      (p.val ≠ 1 → ∀ t > (0:ℝ), ‖velocity V t‖ ≤ 2 * ‖f‖ / (|p.val-1| * t)) := by
  obtain ⟨V,hV,_⟩ := realizes (positive p) hf h
  exact ⟨V,hV,strong_solution p hV.1⟩

-- claim: E5-t5-1@1
/-- Recover the trajectory of an energy trace with bounded initial data
and identify its mass at each positive time. -/
theorem energy_mass (p : powers E) (hf : MemLp (⇑f) ⊤ volume)
    (h : EnergyTrace p.val f U) :
    ∃ V, Realizes p.val f U V ∧ ∀ t > (0:ℝ≥0), (∫ x, V t x) = ∫ x, f x := by
  obtain ⟨V,hV,_⟩ := realizes (positive p) hf h
  exact ⟨V,hV,fun _ ht => physical_mass p hV.1 ht⟩

open E5SmoothingEuler

-- claim: E5-t2-4@1
/-- Realize a given energy trace by a trajectory satisfying the same
positive-time estimate as the weak solution. -/
theorem energy_smoothing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (p : powers E) :
    ∃ C > (0:ℝ), ∀ f : State E, MemLp (⇑f) ⊤ volume →
      ∀ U, EnergyTrace p.val f U → ∃ V, Realizes p.val f U V ∧ ∀ t > (0:ℝ≥0),
        eLpNorm (⇑(V t)) ⊤ volume ≤ ENNReal.ofReal
          (C * (t:ℝ)^(-gamma E p.val) * ‖f‖ ^ (gamma E p.val/(finrank ℝ E:ℝ))) := by
  obtain ⟨C,hC,hs⟩ := physical_smoothing E p
  refine ⟨C,hC,?_⟩
  intro f hf U h
  obtain ⟨V,hV,_⟩ := realizes (positive p) hf h
  exact ⟨V,hV,hs f hf V hV.1⟩

#print axioms realizes
#print axioms energy_derivative
#print axioms energy_strong
#print axioms energy_mass
#print axioms energy_smoothing

end NonLocalLib.Application.E5Raw
