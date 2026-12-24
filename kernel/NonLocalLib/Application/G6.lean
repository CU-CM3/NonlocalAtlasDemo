module

public import NonLocalLib.Kernel.Transport

/-!
# G6 · Transport of graph Dirichlet energies

García Trillos and Slepčev, 2015 manuscript, Section 3, (3.1)–(3.3).
The original source URL was read via an indexed copy. The historical
hash was not independently reproduced.
-/

public section
namespace NonLocalLib.Application.G6
open MeasureTheory Filter Topology NonLocalLib.Kernel.Transport

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {u : X → ℝ} {δ ε : ℝ}

-- claim: G6-t1-4@1
/-- Theorem 1.4, two-sided transportation bound for the
unit-ball kernel. Includes the two transported endpoints and the d + 2
power on the radii. It applies to atomic sample measures. The continuum
Γ-limit and almost sure existence of the maps are not concluded here. -/
theorem radius (d : ℕ) (ht : MeasurePreserving T μ ν) (hu : MemLp u 2 ν)
    (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ) (hδ : 0 ≤ δ) (he : 2 * δ < ε) :
    ((ε - 2*δ) / ε)^(d+2) * energy μ d 2 (ε-2*δ) (u ∘ T) ≤ energy ν d 2 ε u ∧
    energy ν d 2 ε u ≤ ((ε + 2*δ) / ε)^(d+2) * energy μ d 2 (ε+2*δ) (u ∘ T) :=
  sandwich (p := 2) ht (by simpa using hu) hd hδ he d

#print axioms radius

end NonLocalLib.Application.G6
