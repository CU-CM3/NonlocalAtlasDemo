module

public import NonLocalLib.Application.G8VoidsDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · Almost sure lower bound in the transport estimate of Theorem A.3

Calder and Slepčev, arXiv:1810.04351v2 (2019), pp. 34–35.
SHA256 0093ab40a5a062d1c18644e883ed68ec6562d95800aa89e50d2e0fcb4ea27f10.

The density is extended by zero. From the sampling law, we estimate
the first two moments of the mass with no nearby sample. A summable
bound on the probability of full coverage along dyadic sizes gives
a lower bound for all large samples. No concentration bound is assumed.
There is no matching upper bound or construction of maps in this result.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {B : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E}
open Module

-- claim: G8-ta-3@1
/-- The lower half of (83) in dimensions at least three. The same
bound in the plane has logarithm exponent 1/2, not the sharp 3/4.
The estimate is simultaneous for all admissible transport maps. -/
theorem transport_lower (h : Sample P μ Z) (he : μ = volume.withDensity ρ)
    (hp : 0 < B) (hb : ∀ᵐ x ∂volume, ρ x ≤ ENNReal.ofReal B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ T : E → E, MeasurePreserving T μ (empirical (fun i => Z i ω) n) →
        ENNReal.ofReal (c * (log n / (n:ℝ)) ^ (finrank ℝ E:ℝ)⁻¹) ≤ displacement μ T := by
  obtain ⟨K,hK,hg⟩ := density_growth he hp hb
  refine ⟨factor (finrank ℝ E) K,factor_pos _ hK,?_⟩
  filter_upwards [h.all_sizes hg finrank_pos.ne' hK] with ω hw
  filter_upwards [hw] with n hn
  obtain ⟨N,r,hN,hr,hole⟩ := hn
  intro T ht
  exact (ENNReal.ofReal_le_ofReal hr).trans (distance_bound hole hN ht)

#print axioms transport_lower

end NonLocalLib.Application.G8.Voids
