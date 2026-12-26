module

public import NonLocalLib.Application.E6DecayEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Extinction from the initial trace of a weak solution

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
PDF p. 8 Definition 3.1, p. 28 Section 9 and p. 33 Theorem 9.4.

The datum is a function with the displayed endpoint moment. Its L¹
integrability is deduced from the initial trace condition in the
definition of solution. Existence for integrable data at the endpoint
itself is the separate conclusion of endpoint_extinction.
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


-- claim: E6-t9-4@1
/-- Theorem 9.4 as an implication for every solution. The only
Lebesgue-space condition on the input function is the endpoint
moment. The entire solution class in §9 is covered since a strong
solution is in particular a weak solution. -/
theorem trace_extinction (hσ : σ ∈ Ioo (0:ℝ) (min 2 (finrank ℝ E:ℝ)))
    (hm : m ∈ Ioo (0:ℝ) (((finrank ℝ E:ℝ)-σ)/(finrank ℝ E:ℝ)))
    (datum : E → ℝ)
    (hf : MemLp datum (ENNReal.ofReal ((1-m)*(finrank ℝ E:ℝ)/σ)) volume)
    (U : ℝ≥0 → State E)
    (hu : FourierWeak (σ := σ) ⟨hσ.1,(lt_min_iff.mp hσ.2).1⟩ m (U 0) U)
    (hi : ⇑(U 0) =ᵐ[volume] datum) :
    Integrable datum volume ∧
      ∃ τ > (0:ℝ≥0), ∀ t ≥ τ, ⇑(U t) =ᵐ[volume] 0 := by
  have h₁ : Integrable datum volume := (L1.integrable_coeFn (U 0)).congr hi
  have h₂ : MemLp (⇑(U 0)) (ENNReal.ofReal ((1-m)*(finrank ℝ E:ℝ)/σ)) volume :=
    MemLp.ae_eq hi.symm hf
  obtain ⟨ho,hN⟩ := lt_min_iff.mp hσ.2
  obtain ⟨_,V,_,_,_,_,hv,hT⟩ :=
    endpoint_extinction (σ := σ) ⟨hσ.1,ho⟩ hN hm (U 0) h₂
  refine ⟨h₁,?_⟩
  rw [hv U hu]
  exact hT

#print axioms trace_extinction

end Spectral

end NonLocalLib.Application.E6Continue
