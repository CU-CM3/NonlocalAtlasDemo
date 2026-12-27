module

public import NonLocalLib.Application.E4ForceCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Both error terms fit the original scaling
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
def multiplier (p K : ℝ) := (1+K)^((p-1)⁻¹)

theorem multiplier_pos (p : ℝ) (hK : 0 ≤ K) : 0 < multiplier p K := by
  unfold multiplier;positivity

theorem finance (hp : 1 < p) (hK : 0 ≤ K) (hR : 0 < R) (hU : 0 < U) (hF : 0 ≤ F)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hd : δ*(p-1) ≤ σ-N*b)
    (hf : (R^(σ-N*b)*F)^((p-1)⁻¹) ≤ U) :
    Budget p σ N b δ R F (K * U^(p-1)*R^(-σ)) (multiplier p K * U / R^δ) := by
  have hl := multiplier_pos p hK
  have h : 0 < p-1 := sub_pos.mpr hp
  have hf' := rpow_le_rpow (by positivity) hf h.le
  rw [rpow_inv_rpow (by positivity) h.ne'] at hf'
  have he : (multiplier p K * U / R^δ)^(p-1) =
      ((1+K) * U^(p-1))/R^(δ*(p-1)) := by
    rw [div_rpow (by positivity) (by positivity),mul_rpow hl.le hU.le,
      ← rpow_mul hR.le,multiplier,rpow_inv_rpow (by positivity) h.ne']
  refine ⟨by positivity,hF,by positivity,hb,hb',hd,?_,?_⟩
  · rw [he,rpow_sub hR,← mul_div_assoc,mul_comm F]
    exact div_le_div_of_nonneg_right
      (hf'.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hK))) (by positivity)
  rw [he,rpow_sub hR,← mul_div_assoc,mul_assoc _ (R^(-σ)) (R^σ),
    ← rpow_add hR,neg_add_cancel,rpow_zero,mul_one]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity)

end NonLocalLib.Application.E4.Force
