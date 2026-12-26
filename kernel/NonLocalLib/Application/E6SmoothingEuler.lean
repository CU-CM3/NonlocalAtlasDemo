module

public import NonLocalLib.Application.E6StepIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The smoothing exponents from a signed implicit grid

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011).
PDF pp. 24–26, Theorem 8.2 and (8.5).
SHA256 0e97ec416a842660760f7e0d31aa751537ec9835ac9c6c57074ed279eea639b1.

This version states exactly how the endpoint is obtained from the
elliptic approximation. All moment and supremum estimates are derived
on the grid. Existence of the grid and its convergence to a specified
endpoint are separate from the smoothing estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6SmoothingEuler
open Set MeasureTheory Real Module Filter Topology E6Mild E6MildTests
open E6StepRows E6StepIteration NonLocalLib.Kernel.ContractiveExtension
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m σ p c : ℝ}

def gammaP (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m σ p : ℝ) :=
  (m-1 + σ*p/(finrank ℝ E:ℝ))⁻¹

def deltaP (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m σ p : ℝ) :=
  σ*p*gammaP E m σ p / (finrank ℝ E:ℝ)

theorem exponent_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (hσ : 0 < σ)
    (hp : (1-m)*(finrank ℝ E:ℝ)/σ < p) : 0 < decay E m p σ := by
  have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have h := (div_lt_iff₀ hσ).mp hp
  rw [decay,ratio,← mul_div_assoc]
  rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ hd]
  linarith only [h]

-- archived version: E6-t8-2@2
/-- Estimate (8.5) for the L¹ limit of the implicit formula for the
whole-space fractional jump resolvent. For the paper take Euclidean
space, volume, and c equal to half the principal-value constant. -/
theorem smoothing (μ : Measure E) [μ.IsAddHaarMeasure]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hc : 0 < c)
    (hp : max 1 ((1-m)*(finrank ℝ E:ℝ)/σ) < p) :
    ∃ C > (0:ℝ), ∀ (J : Resolver μ), Stationary μ (jumps μ σ c) m J →
      ∀ f : bounded μ, ∀ t > (0:ℝ≥0), ∀ U : Lp ℝ 1 μ,
      Tendsto (fun n => ((J (width t n))^[n+1] f).val) atTop (𝓝 U) →
      ∀ᵐ x ∂μ, |U x| ≤ C * (t:ℝ)^(-gammaP E m σ p) *
        normP μ p f.val ^ (deltaP E m σ p) := by
  have hβ := exponent_pos E hσ.1 (max_lt_iff.mp hp).2
  refine ⟨_,scale_pos μ hm hc hβ,?_⟩
  intro J hJ f t ht U hU
  have hγ : gammaP E m σ p = (decay E m p σ)⁻¹ := by
    unfold gammaP decay ratio
    congr 1
    ring
  have hδ : deltaP E m σ p = p * ratio E σ * (decay E m p σ)⁻¹ := by
    rw [deltaP,hγ,ratio]
    ring
  rw [hγ,hδ]
  exact E6StepIteration.smoothing hm (max_lt_iff.mp hp).1.le hσ.1 hc hβ hJ ht hU

#print axioms smoothing

end NonLocalLib.Application.E6SmoothingEuler
