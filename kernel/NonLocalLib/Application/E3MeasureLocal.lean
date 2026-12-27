module

public import NonLocalLib.Application.E3MeasureApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Strong convergence at lower moments on every ball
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


variable {uj gj fj wj : ℕ → E → ℝ} {ext : E → ℝ}
variable {dta : Approximation μ ν Ω p σ L u}
theorem LocalLimit.less (h : LocalLimit μ q u uj) (hb : 0 < b) (hq : b ≤ q)
    (o : E) (hr : 0 < r) :
    Integrable (fun y => |u y|^b) (μ.restrict (ball o r)) := by
  have ha := Moment.of_average h.measurable (h.member o r hr) hr (hb.trans_le hq)
    (le_max_right 1 (average μ q u o r))
  exact (ha.less (lt_max_of_lt_left zero_lt_one) hb hq).1

theorem LocalLimit.lower_limit (h : LocalLimit μ q u uj) (hb : 0 < b) (hq : b ≤ q)
    (hm : ∀ j, Measurable (uj j)) (o : E) (hr : 0 < r) :
    Tendsto (fun j => ∫ x in ball o r, |(uj j-u) x|^b ∂μ) atTop (𝓝 0) := by
  have hq₀ := hb.trans_le hq
  let A (j : ℕ) := average μ q (uj j-u) o r + 1/((j:ℝ)+1)
  have ht : Tendsto A atTop (𝓝 0) := by
    have hh := (((h.conv o r hr).div_const (μ.real (ball o r))).rpow_const
      (p := q⁻¹) (Or.inr (by positivity))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [A,E4.Bound.average,zero_div,Real.zero_rpow (inv_pos.mpr hq₀).ne',add_zero] using hh
  have he := (ht.rpow_const (p := b) (.inr hb.le)).const_mul (2*μ.real (ball o r))
  rw [Real.zero_rpow hb.ne',mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun j => integral_nonneg (pth_nn _ _)) ?_
  intro j
  have hh := Moment.of_average ((hm j).sub h.measurable) (h.finite j o r hr) hr hq₀
    (show average μ q (uj j-u) o r ≤ A j from le_add_of_nonneg_right (by positivity))
  exact (hh.less (add_pos_of_nonneg_of_pos (avg_nn _ _ _ _ _) (by positivity)) hb hq).2

end NonLocalLib.Application.E3.MeasureData
