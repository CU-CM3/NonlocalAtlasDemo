module

public import NonLocalLib.Application.E6SmoothingEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Smoothing from L¹ for the order-one boundary equation

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
PDF p. 7, Theorem 2.4 and (2.7).
SHA256 1733ffa92765e8e14fa16b15eb498521d99b8c19c5647881eb47924b8d5b27aa.

The step uses the jump representation of the order-one operator.
Identification of that representation with the harmonic extension
and convergence of the time-discrete solutions are separate issues.
The case p = 1 uses contraction against zero at each time step.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5SmoothingEuler
open Set MeasureTheory Real Module Filter Topology E6Mild E6MildTests
open E6StepRows E6StepIteration NonLocalLib.Kernel.ContractiveExtension
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m c : ℝ}

def gamma (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℝ) :=
  (m-1 + 1/(finrank ℝ E:ℝ))⁻¹

-- archived version: E5-t2-4@2
/-- The mass-based bound for signed bounded data for any endpoint
obtained by the order-one jump resolvent formula. -/
theorem smoothing (μ : Measure E) [μ.IsAddHaarMeasure] (hm : 0 < m) (hc : 0 < c)
    (hcrit : ((finrank ℝ E:ℝ)-1)/(finrank ℝ E:ℝ) < m) :
    ∃ C > (0:ℝ), ∀ (J : Resolver μ), Stationary μ (jumps μ 1 c) m J →
      ∀ f : bounded μ, ∀ t > (0:ℝ≥0), ∀ U : Lp ℝ 1 μ,
      Tendsto (fun n => ((J (width t n))^[n+1] f).val) atTop (𝓝 U) →
      ∀ᵐ x ∂μ, |U x| ≤ C * (t:ℝ)^(-gamma E m) *
        ‖f.val‖ ^ (gamma E m/(finrank ℝ E:ℝ)) := by
  have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hβ : 0 < decay E m 1 1 := by
    apply E6SmoothingEuler.exponent_pos E zero_lt_one
    rw [div_one]
    linarith only [(div_lt_iff₀ hd).mp hcrit]
  refine ⟨_,scale_pos μ hm hc hβ,?_⟩
  intro J hJ f t ht U hU
  have hγ : gamma E m = (decay E m 1 1)⁻¹ := by rw [gamma,decay,ratio,one_mul]
  have hδ : gamma E m/(finrank ℝ E:ℝ) = 1 * ratio E 1 * (decay E m 1 1)⁻¹ := by
    rw [hγ,ratio]
    ring
  have he : ‖f.val‖ = normP μ 1 f.val := by
    simp only [normP,E6StepMoment.mass,inv_one,rpow_one,L1.norm_eq_integral_norm,
      Real.norm_eq_abs]
  rw [he,hδ,hγ]
  exact E6StepIteration.smoothing hm le_rfl zero_lt_one hc hβ hJ ht hU

#print axioms smoothing

end NonLocalLib.Application.E5SmoothingEuler
