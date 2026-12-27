module

public import NonLocalLib.Application.E1OscHarmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Estimating the starting height by the Lp mean and tail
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

omit [BorelSpace E] [Nontrivial E] in
theorem choose_height (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hd : 0 < D)
    (Z σ : ℝ) : ∃ C ≥ (1:ℝ), unitVol μ ≤ unit μ p Z D * C^p ∧ (4:ℝ)^σ ≤ C^(p-1) := by
  have hn := unit_pos' μ hd p Z
  obtain ⟨C,hC,h₁,h₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (((tendsto_rpow_atTop (zero_lt_one.trans hp)).eventually
      (eventually_ge_atTop (unitVol μ / unit μ p Z D))).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop ((4:ℝ)^σ))))).exists
  exact ⟨C,hC,(div_le_iff₀' hn).mp h₁,h₂⟩

theorem start_average (hp : 0 < p) (hR : 0 < R) (hC : 0 < C)
    (hc : unitVol μ ≤ unit μ p Z D * C^p)
    (hD : 0 < D) (h : C*average μ p u o R ≤ H) :
    (∫ x in ball o R, |u x|^p ∂μ) ≤ unit μ p Z D * R^(dim E) * H^p := by
  have hv := unit_pos μ
  have hn := unit_pos' μ hD p Z
  have hm := avg_nn μ p u o R
  have h₀ := rpow_le_rpow (mul_nonneg hC.le hm) h hp.le
  rw [mul_rpow hC.le hm] at h₀
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ R^(dim E)*average μ p u o R ^ p by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ unit μ p Z D * R^(dim E) by positivity)
  have h₃ : unitVol μ * (R^(dim E) * average μ p u o R ^ p) =
      (∫ x in ball o R, |u x|^p ∂μ) := by rw [avg_pow hp hR];field_simp
  linarith only [h₁,h₂,h₃]

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem start_tail (hp : 1 < p) (hs : 0 < σ) (hρ : 0 < ρ)
    (h₁ : ρ ≤ r) (h₂ : R ≤ 4*ρ) (hR : 0 < R)
    (hC : 0 < C) (hc : (4:ℝ)^σ ≤ C^(p-1))
    (hu : Remote μ p (dim E+σ) u) (h : C * tailSize μ p σ u o ρ ≤ H) :
    R^σ * outside μ p σ u o r ≤ H^(p-1) := by
  have h₀ := tail_nn μ p σ u o hρ
  have hv := rpow_le_rpow (mul_nonneg hC.le h₀) h (sub_nonneg.mpr hp.le)
  rw [mul_rpow hC.le h₀,tail_power hp hρ] at hv
  refine (mul_le_mul (rpow_le_rpow hR.le h₂ hs.le) (remote_mono hu o hρ h₁)
    (outside_nn _ _ _ _ _ _) (by positivity)).trans (le_trans ?_ hv)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 4) hρ.le,mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (outside_nn _ _ _ _ _ _))

end NonLocalLib.Application.E1.Osc
