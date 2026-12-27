module

public import NonLocalLib.Application.E3LowerGeometry
public import NonLocalLib.Application.E3LowerAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Quantitative improvement of the moment in each row
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def threshold (N β D : ℝ) := (4^N*(32*D))^(1+β)

theorem threshold_pos (N β : ℝ) (hD : 0 < D) : 0 < threshold N β D := by
  unfold threshold
  positivity

theorem row_bound (hp : 1 < p) (hs : 0 < σ) (hσ : σ < dim E) (hR : 0 < R)
    (hx : x ∈ ball o (R/2)) (hφ : Ramp o R (R/8) φ) (hx' : 0 ≤ u x)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (hk : ∀ᵐ y ∂μ, shell (dim E+σ) x y ≤ K₀ x y)
    (hm : Lift μ u o R R (p-1) A) (hA : 0 < A)
    (he : D = spread (unitVol μ) p A) (hb : β = power (dim E) p σ)
    (hj : Integrable (fun y => |work p β 0 K₀ u φ (x,y)|) μ) :
    level (u x)^((1+β)*(p-1)) ≤ threshold (dim E) β D +
      slopeCost (dim E) (unitVol μ) p σ β D * R^σ*
        (∫ y, |work p β 0 K₀ u φ (x,y)| ∂μ) := by
  obtain ⟨hb₀,hb₁⟩ : 0 < β ∧ β ≤ 1 := hb.symm ▸ power_range dim_pos hp hs hσ
  have hD : 0 < D := he.symm ▸ spread_pos (unit_pos μ) p hA
  have ht := level_pos (u x)
  let r := radiusAt (dim E) R D (level (u x)^(p-1))
  have hr : 0 < r := radius_pos _ hR hD (by positivity)
  rcases le_total r (R/4) with hr' | hr'
  · have h₀ := short_row hp hb₀ hb₁ (add_pos dim_pos hs).le hr hr' hx hφ hx' hn hk hm hj
    exact le_add_of_nonneg_of_le (threshold_pos _ _ hD).le
      (absorption dim_pos (unit_pos μ) hp hR hA ht he rfl hb h₀)
  have h₀ := large_radius dim_pos hR hD (rpow_pos_of_pos ht (p-1)) hr'
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg
    (mul_nonneg (slopeCost_pos _ _ _ (unit_pos μ) hb₀ hD).le (by positivity))
    (integral_nonneg (fun _ => abs_nonneg _)))
  rw [mul_comm (1+β),rpow_mul ht.le]
  exact rpow_le_rpow (by positivity) h₀ (by positivity)

end NonLocalLib.Application.E3.Lower
