module

public import NonLocalLib.Application.E3MeasureBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Vanishing of the entire error gauge for every fixed ball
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
theorem Approximation.small_outer (a₀ : Approximation μ ν Ω p σ L u)
    (ho : Orders μ p σ) (o : E) (hr : 0 < r) :
    Tendsto (fun j => E4.Bound.outside μ p σ (a₀.uj j-u) o r) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball o).mp a₀.bounded
  have hi := hR.trans (ball_subset_ball (le_max_left R r))
  have h₀ := hr.trans_le (le_max_right R r)
  have hq := (expo_ge p).trans a₀.order
  have h₁ := a₀.strong.lower_limit (sub_pos.mpr ho.exp) hq (fun j => (a₀.energy j).measurable) o h₀
  have h₂ := (a₀.enclosing ho.exp hi h₀).add (h₁.const_mul (r^(-(dim E+σ))))
  rw [mul_zero,add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun j => outside_nn _ _ _ _ _ _) ?_
  intro j
  have hw := (ho.of_space (a₀.energy j)).sub (a₀.profile ho) ho.exp
  have hm := Moment.of_average hw.measurable (hw.localQ o _ h₀) h₀ (expo_pos p)
    (le_max_right 1 (average μ (expo p) (a₀.uj j-u) o (max R r)))
  exact region (add_pos dim_pos ho.pos) hr (le_max_right R r)
    (hm.less (lt_max_of_lt_left zero_lt_one) (sub_pos.mpr ho.exp) (expo_ge p)).1 hw.remote

theorem Approximation.vanish (a₀ : Approximation μ ν Ω p σ L u)
    (ho : Orders μ p σ) (o : E) (hr : 0 < r) :
    Tendsto (fun j => gauge μ p σ (a₀.uj j-u) o r) atTop (𝓝 0) := by
  have hq := inv_pos.mpr (expo_pos p)
  have hp := inv_pos.mpr (sub_pos.mpr ho.exp)
  have h₁ := a₀.strong.lower_limit (expo_pos p) a₀.order (fun j => (a₀.energy j).measurable) o hr
  have h₂ := ((h₁.div_const (μ.real (ball o r))).rpow_const (Or.inr hq.le)).add
    (((a₀.small_outer ho o hr).const_mul (r^σ)).rpow_const (Or.inr hp.le))
  simpa only [gauge,E4.Bound.average,tailSize,zero_div,mul_zero,Real.zero_rpow hq.ne',
    Real.zero_rpow hp.ne',add_zero] using h₂

#print axioms Approximation.vanish

end NonLocalLib.Application.E3.MeasureData
