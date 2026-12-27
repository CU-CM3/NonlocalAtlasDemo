module

public import NonLocalLib.Application.E3MeasureDissipation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The sampling radius tracks the size of the solution difference
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def radiusAt (N R A t : ℝ) := R*(32*A/t)^(N⁻¹)

theorem radius_pos (N : ℝ) (hR : 0 < R) (hA : 0 < A) (ht : 0 < t) :
    0 < radiusAt N R A t := by unfold radiusAt;positivity

theorem radius_pow (hN : 0 < N) (hR : 0 < R) (hA : 0 < A) (ht : 0 < t) :
    (radiusAt N R A t)^N = R^N*(32*A/t) := by
  rw [radiusAt,mul_rpow hR.le (by positivity),rpow_inv_rpow (by positivity) hN.ne']

theorem small_volume (μ : Measure E) [μ.IsAddHaarMeasure] (o x : E)
    (hR : 0 < R) (hA : 0 < A) (ht : 0 < t) :
    μ.real (ball x (radiusAt (dim E) R A t)) = μ.real (ball o R)*(32*A/t) := by
  rw [volume_formula μ x (radius_pos _ hR hA ht),volume_formula μ o hR,
    radius_pow dim_pos hR hA ht,mul_assoc]

theorem full_volume (μ : Measure E) [μ.IsAddHaarMeasure] (o : E)
    (hR : 0 < R) (hA : 0 < A) (ht : A/4 ≤ t) :
    unitVol μ*(radiusAt (dim E) R A t)^(dim E) / 128 ≤ μ.real (ball o R) := by
  have ht' : 0 < t := by linarith
  have he : 32*A/t ≤ 128 := (div_le_iff₀ ht').mpr (by linarith)
  rw [← volume_formula μ o (radius_pos _ hR hA ht'),small_volume μ o o hR hA ht',
    div_le_iff₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left he ENNReal.toReal_nonneg

theorem half_volume (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hR : 0 < R) :
    μ.real (ball o (R/2)) ≤ μ.real (ball o R)/2 := by
  have h₀ : (2:ℝ) ≤ 2^(dim E) := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (dim_one (E:=E))
  rw [volume_formula μ o (half_pos hR),volume_formula μ o hR,
    div_rpow hR.le two_pos.le,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (unit_pos μ).le (by positivity)) two_pos h₀

end NonLocalLib.Application.E3.MeasureData
