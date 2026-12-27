module

public import NonLocalLib.Application.E4GainMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A strict contraction for dyadic recovery
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E3.Excess

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}
def twist (q ε : ℝ) := ((1+ε)/2)^q

theorem twist_nn (q : ℝ) (he : 0 ≤ ε) : 0 ≤ twist q ε := by unfold twist;positivity

theorem twist_choice (hq : 0 < q) (hd : D < q) :
    ∃ ε : ℝ, 0 < ε ∧ twist q ε * 2^D < 1 := by
  have h : twist q 0 * 2^D < 1 := by
    rw [twist,add_zero,div_rpow zero_le_one two_pos.le,one_rpow,one_div,
      inv_mul_lt_iff₀ (by positivity),mul_one]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) hd
  have hc : ContinuousAt (fun e => twist q e * 2^D) 0 := by
    unfold twist
    exact (((continuousAt_const.add continuousAt_id).div_const _).rpow_const
      (.inr hq.le)).mul continuousAt_const
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), twist q e * 2^D < 1 :=
    (hc.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have ha : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  exact (ha.and hh).exists

theorem dyadic_split (hq : 0 < q) (he : 0 < ε) (h : 2*x = y-z) :
    |x|^q ≤ twist q ε*|y|^q + twist q ε⁻¹*|z|^q := by
  have hh := abs_sub y z
  rw [← h,abs_mul,abs_of_pos two_pos] at hh
  rcases le_total |z| (ε*|y|) with ht|ht
  · have h₁ : |x| ≤ ((1+ε)/2)*|y| := by linarith
    have h₂ := rpow_le_rpow (abs_nonneg _) h₁ hq.le
    rw [mul_rpow (by positivity) (abs_nonneg _)] at h₂
    exact h₂.trans (le_add_of_nonneg_right
      (mul_nonneg (twist_nn q (inv_nonneg.mpr he.le)) (by positivity)))
  have ht' : |y| ≤ ε⁻¹*|z| := (le_inv_mul_iff₀ he).mpr ht
  have h₁ : |x| ≤ ((1+ε⁻¹)/2)*|z| := by linarith
  have h₂ := rpow_le_rpow (abs_nonneg _) h₁ hq.le
  rw [mul_rpow (by positivity) (abs_nonneg _)] at h₂
  exact h₂.trans (le_add_of_nonneg_left (mul_nonneg (twist_nn q he.le) (by positivity)))

end NonLocalLib.Application.E4.Gain
