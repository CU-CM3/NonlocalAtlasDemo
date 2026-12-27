module

public import NonLocalLib.Application.E1OscMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The exponent and the uniform constant in estimate (3.2)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

def powerCost (μ : Measure E) (p C : ℝ) := unitVol μ * C^p * (2:ℝ)^p

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem power_cost (μ : Measure E) (hp : 0 < p) (hr : 0 < r)
    (hR : 0 < R) (hC : 0 < C) (hA : 0 ≤ A) (hT : 0 ≤ T₀) (α : ℝ) :
    unitVol μ * r^N * (C*(r/R)^α*(A+T₀))^p ≤
      powerCost μ p C*r^N*(r/R)^(α*p)*(A^p+T₀^p) := by
  have hV : 0 ≤ unitVol μ := ENNReal.toReal_nonneg
  rw [mul_rpow (by positivity) (by positivity),mul_rpow hC.le (by positivity),
    ← rpow_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_power hp.le hA hT) (by positivity))
    (by positivity)).trans_eq ?_
  unfold powerCost
  ring

theorem mean_decay (hp : 0 < p) (hr : 0 < r) (hR : 0 < R) (hC : 0 < C)
    (hT : 0 ≤ T₀) (h :
      Y ≤ unitVol μ * r^(dim E) * (C*(r/R)^α*(average μ p u o (2*R)+T₀))^p) :
    Y ≤ powerCost μ p C*r^(dim E)*(r/R)^(α*p)*
      ((∫ y in ball o (2*R), |u y|^p ∂μ) / μ.real (ball o (2*R))+T₀^p) := by
  have he := h.trans (power_cost μ hp hr hR hC (avg_nn μ p u o (2*R)) hT α)
  rwa [avg_pow hp (by positivity),← volume_formula μ o (by positivity : 0 < 2*R)] at he

end NonLocalLib.Application.E1.Osc
