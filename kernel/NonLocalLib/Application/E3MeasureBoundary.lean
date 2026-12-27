module

public import NonLocalLib.Application.E3MeasureLocal
public import NonLocalLib.Application.E3MeasureExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Recover the limit profile from the exterior datum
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
theorem Approximation.profile (a₀ : Approximation μ ν Ω p σ L u) (ho : Orders μ p σ) :
    Profile μ p σ u := by
  refine ⟨a₀.strong.measurable,fun o _ hr => a₀.strong.less (expo_pos p) a₀.order o hr,?_⟩
  intro o r hr
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball o).mp a₀.bounded
  have hi := hR.trans (ball_subset_ball (le_max_left R r))
  have h₀ := hr.trans_le (le_max_right R r)
  have h₁ := a₀.strong.less (sub_pos.mpr ho.exp) ((expo_ge p).trans a₀.order) o h₀
  exact region_int (add_pos dim_pos ho.pos) hr a₀.strong.measurable h₁
    ((a₀.tail o _ h₀).congr (outside_eq p _ hi a₀.exterior).symm)

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Approximation.enclosing (a₀ : Approximation μ ν Ω p σ L u) (hp : 1 < p)
    (hi : Ω ⊆ ball o R) (hR : 0 < R) :
    Tendsto (fun j => E4.Bound.outside μ p σ (a₀.uj j-u) o R) atTop (𝓝 0) := by
  have h₀ := ((a₀.outer o R hR).rpow_const (p := p-1)
    (Or.inr (sub_nonneg.mpr hp.le))).div_const (R^σ)
  rw [Real.zero_rpow (sub_pos.mpr hp).ne',zero_div] at h₀
  apply h₀.congr'
  filter_upwards with j
  rw [tail_power hp hR,mul_div_cancel_left₀ _ (by positivity : (R:ℝ)^σ ≠ 0)]
  refine integral_congr_ae (outside_eq _ _ hi ?_).symm
  filter_upwards [a₀.prescribed j,a₀.exterior] with y hy hv
  intro hy'
  simp only [Pi.sub_apply,hy hy',hv hy']

end NonLocalLib.Application.E3.MeasureData
