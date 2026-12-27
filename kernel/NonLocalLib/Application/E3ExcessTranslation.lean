module

public import NonLocalLib.Application.E3ExcessShrink
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Ball averages and translations of moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

def Price (μ : Measure E) (p σ K : ℝ) : Prop :=
  (2:ℝ)^(expo p)*(1+2^(expo p)) ≤ K^(expo p) ∧
    (2:ℝ)^(p-1)*(1+2^(p-1)*price μ p σ) ≤ K^(p-1)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem choose_price (μ : Measure E) (hp : 1 < p) (σ : ℝ) : ∃ K > (0:ℝ), Price μ p σ K :=
  ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_rpow_atTop (expo_pos p)).eventually
      (eventually_ge_atTop ((2:ℝ)^(expo p)*(1+2^(expo p))))).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
        (eventually_ge_atTop ((2:ℝ)^(p-1)*(1+2^(p-1)*price μ p σ)))))).exists

theorem mean_shift (hu : Integrable u (μ.restrict (ball o R))) (hr : 0 < R) (c : ℝ) :
    |ballMean μ u o R - c| ≤ firstMean μ (delta u c) o R := by
  let _ := finite_ball μ o R
  have hv := vol_pos μ o hr
  have he : ballMean μ u o R - c = (∫ x in ball o R, delta u c x ∂μ)/μ.real (ball o R) := by
    unfold ballMean delta
    rw [integral_sub hu (integrable_const c),setIntegral_const,smul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ hv.ne']
  rw [he,abs_div,abs_of_pos hv]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hv.le

theorem translated_bound (h : 0 ≤ q) (hu : |c| ≤ 2*H) (v : ℝ) :
    |v-c|^q ≤ 2^q*(|v|^q+(2*H)^q) := by
  have hh := (abs_nonneg c).trans hu
  exact (rpow_le_rpow (abs_nonneg _) ((abs_sub v c).trans
    (add_le_add (le_refl _) hu)) h).trans (sum_power h (abs_nonneg _) hh)

end NonLocalLib.Application.E3.Excess
