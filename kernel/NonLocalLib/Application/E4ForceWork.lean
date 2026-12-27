module

public import NonLocalLib.Application.E4ForceComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A signed Caccioppoli inequality for the ramp test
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
theorem work (hp : 1 < p) (x y : ℝ) : flux p x y * (x-y) = |x-y|^p := by
  have h (v w : ℝ) (hv : w ≤ v) : flux p v w * (v-w) = |v-w|^p := by
    have ha := sub_nonneg.mpr hv
    rw [PowerTest.positive hp hv,abs_of_nonneg ha]
    conv_lhs => rhs;rw [← rpow_one (v-w)]
    rw [← rpow_add' ha (show p-1+1 ≠ 0 by linarith),sub_add_cancel]
  rcases le_total y x with h' | h'
  · exact h x y h'
  rw [PowerTest.swap,← neg_sub y x,neg_mul_neg,abs_neg]
  exact h y x h'

private theorem ordered_work (hp : 1 < p) (hv : |v| ≤ 1) (hy : 0 ≤ y) (h : y ≤ x)
    (u : ℝ) :
    0 ≤ flux p u v * (u*x^p-v*y^p) + p^p*|x-y|^p := by
  have hx := hy.trans h
  have hp' := zero_lt_one.trans hp
  have he := Gain.mixedYoung (sub_nonneg.mpr hp.le) one_pos (sub_add_cancel p 1)
    (mul_nonneg (abs_nonneg (u-v)) hx) (mul_nonneg hp'.le (abs_nonneg (x-y)))
  rw [rpow_one, mul_rpow (abs_nonneg _) hx,mul_rpow (abs_nonneg _) hx,
    mul_rpow hp'.le (abs_nonneg _)] at he
  have h₀ : -(flux p u v * v * (x^p-y^p)) ≤ |u-v|^(p-1)*(p*x^(p-1)*|x-y|) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,flux_abs hp]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hv)
      (power_gap hp hx hy le_rfl h) (abs_nonneg _) (by positivity)
  have h₁ := congrArg (fun z : ℝ => z * x^p) (work hp u v)
  linarith only [h₀,h₁,he]

theorem mixed_work (hp : 1 < p) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ flux p u v * (u*x^p-v*y^p) + p^p*|x-y|^p := by
  rcases le_total y x with h | h
  · exact ordered_work hp hv hy h u
  rw [PowerTest.swap,← neg_sub (v*y^p),neg_mul_neg,abs_sub_comm x y]
  exact ordered_work hp hu hx h v

end NonLocalLib.Application.E4.Force
