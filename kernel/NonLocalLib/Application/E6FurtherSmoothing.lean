module

public import NonLocalLib.Application.E6FurtherUniqueness
public import NonLocalLib.Application.E6SmoothingEuler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Smoothing of Fourier weak solutions

The implicit-iteration estimate now applies to every solution of the
original compact-test equation. In particular neither an auxiliary
resolvent nor a convergence assumption is part of the hypotheses.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6StepIteration E6SmoothingEuler

-- claim: E6-t8-2@1
/-- Theorem 8.2, arXiv:1104.0306v1 p. 24, formula (8.5). The constant
is chosen before the datum, solution and time. The boundedness of the
datum is not used to determine it. -/
theorem weak_smoothing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) {p : ℝ}
    (hp : max 1 ((1-m)*(finrank ℝ E:ℝ)/σ) < p) :
    ∃ C > (0:ℝ), ∀ f : State E, MemLp (⇑f) ⊤ volume →
      ∀ U, FourierWeak hσ m f U → ∀ t > (0:ℝ≥0),
        eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal
          (C * (t:ℝ)^(-gammaP E m σ p) * normP volume p f ^ (deltaP E m σ p)) := by
  have hc : 0 < coefficient E σ := coefficient_pos hσ
  obtain ⟨C,hC,hs⟩ := E6SmoothingEuler.smoothing (volume : Measure E) hσ hm hc hp
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ hc hm
  refine ⟨C,hC,?_⟩
  intro f hf U hU t ht
  let v : bounded (volume : Measure E) := ⟨f,hf⟩
  have hu : T.evolve t f = (T.run t v).val := T.agree t v
  have he := hs J hT.equation v t ht (T.run t v).val (hT.limit v t ht)
  rw [hU.identify hm hT t,hu,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_bound
  simpa only [Real.norm_eq_abs] using he

#print axioms weak_smoothing

end Spectral

end NonLocalLib.Application.E6Continue
