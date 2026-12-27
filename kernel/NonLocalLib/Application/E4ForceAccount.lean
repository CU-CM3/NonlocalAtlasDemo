module

public import NonLocalLib.Application.E4ForceLocalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Moving the tail from the data radius to half the radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
def reserve (μ : Measure E) (p σ : ℝ) :=
  2 * tariff p (dim E+σ) * ((1/2:ℝ)^(-σ)*price μ p σ + Gain.carry μ p σ)

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem reserve_nn (μ : Measure E) (p σ : ℝ) : 0 ≤ reserve μ p σ :=
  mul_nonneg (mul_nonneg two_pos.le (tariff_pos _ _).le)
    (add_nonneg (mul_nonneg (by positivity) (integral_nonneg (gain_pos _ _))) (Gain.carry_nn _ _ _))

private theorem half_power (hR : 0 < R) (σ : ℝ) :
    (R/2)^(-σ) = R^(-σ)*(1/2:ℝ)^(-σ) := by
  rw [← mul_rpow hR.le (by norm_num : (0:ℝ) ≤ 1/2),mul_one_div]

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem charge_at_half (μ : Measure E) (hR : 0 < R) (p σ U : ℝ) :
    2 * charge μ p σ (R/2) U (U^(p-1)*R^(-σ)*Gain.carry μ p σ) =
      reserve μ p σ * U^(p-1)*R^(-σ) := by
  unfold charge reserve
  rw [half_power hR]
  ring

theorem half_tail (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hU : 0 ≤ U)
    (hx : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ U) (hg : Integrable (gain p (dim E+σ)) μ)
    (hr : Remote μ p (dim E+σ) u) (ht : tailSize μ p σ u o R ≤ U) :
    outside μ p σ u o (R/2) ≤ U^(p-1)*R^(-σ)*Gain.carry μ p σ := by
  have h₀ := nearby_tail hp ha (half_pos hR)
    (mem_ball_self (x := o) (show 0 < R-R/2 by linarith)) hU hx hg hr
  have h₁ : outside μ p σ u o R ≤ U^(p-1)*R^(-σ) := by
    rw [rpow_neg hR.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hR _),mul_comm,
      ← tail_power hp hR]
    exact rpow_le_rpow (tail_nn _ _ _ _ _ hR) ht (sub_nonneg.mpr hp.le)
  have h₂ : R/(R/2) = 1/(1/2:ℝ) := by field_simp
  refine h₀.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq ?_)
  rw [half_power hR,h₂]
  unfold Gain.carry
  ring

end NonLocalLib.Application.E4.Force
