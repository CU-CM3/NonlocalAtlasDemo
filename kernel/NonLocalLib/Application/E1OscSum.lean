module

public import NonLocalLib.Application.E1OscGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The power of the data norm and the additive constant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit

variable {θ α T₀ M₀ g : ℝ}

def total (p F U T : ℝ) := (F^((p-1)⁻¹)+U)+(T+1)

def powers (p F U T : ℝ) := F^(p/(p-1))+U^p+T^p+1

theorem total_parts (hp : 1 < p) (hF : 0 ≤ F) (hU : 0 ≤ U) (hT : 0 ≤ T₀) :
    0 < total p F U T₀ ∧ U ≤ total p F U T₀ ∧ T₀ ≤ total p F U T₀ ∧
    F ≤ total p F U T₀ ^ (p-1) := by
  have h := rpow_nonneg hF ((p-1)⁻¹)
  unfold total
  refine ⟨by positivity,by linarith,by linarith,?_⟩
  exact (rpow_inv_rpow hF (sub_pos.mpr hp).ne').symm.trans_le
    (rpow_le_rpow h (by linarith) (sub_nonneg.mpr hp.le))

theorem total_power (hp : 1 < p) (hF : 0 ≤ F) (hU : 0 ≤ U) (hT : 0 ≤ T₀) :
    total p F U T₀ ^ p ≤ (2:ℝ)^p * 2^p * powers p F U T₀ := by
  have hp' := zero_lt_one.trans hp
  have h := rpow_nonneg hF ((p-1)⁻¹)
  have hj := add_le_add (sum_power hp'.le h hU) (sum_power hp'.le hT zero_le_one)
  rw [← rpow_mul hF,inv_mul_eq_div,one_rpow] at hj
  unfold total
  refine (sum_power hp'.le (add_nonneg h hU) (add_nonneg hT zero_le_one)).trans ?_
  refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_
  unfold powers
  ring

theorem slope_uniform (hθ : 0 < θ) (hθ' : θ < 1) (hg : 0 < g)
    (hb : 0 < β) (ha : β ≤ α) :
    slope θ β g ≤ 2*θ^(-α)*max 1 ((2/g)^α) := by
  have hx := rpow_le_rpow_of_exponent_ge hθ hθ'.le (neg_le_neg ha)
  have h : (2/g)^β ≤ max 1 ((2/g)^α) := by
    rcases le_total (2/g) 1 with h|h
    · exact le_max_of_le_left (rpow_le_one (by positivity) h hb.le)
    · exact le_max_of_le_right (rpow_le_rpow_of_exponent_le h ha)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) h
    (by positivity) (by positivity)

end NonLocalLib.Application.E1.Osc
