module

public import NonLocalLib.Application.E4GainPullTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Exact fractional seminorm factor on a ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
def frac (μ : Measure E) (p s : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  (∫ z, density p (dim E+s*p) u z ∂(μ.restrict (ball o R)).prod
    (μ.restrict (ball o R)))^(1/p)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem frac_nn (μ : Measure E) (p s : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :
    0 ≤ frac μ p s u o R := rpow_nonneg (integral_nonneg (dens_pos _ _ _)) _

theorem zoom_seminorm (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 0 < p)
    (s : ℝ) (u : E → ℝ) (o : E) (hR : 0 < R) (hH : 0 < H) :
    (∫ z, density p (dim E+s*p) (zoom u o hR H) z ∂(μ.restrict (ball (0:E) 1)).prod
      (μ.restrict (ball (0:E) 1))) = (R^(s-dim E/p)*frac μ p s u o R)^p / H^p := by
  have hm := (chart_map μ o hR).square
  rw [zoom_density u o hR hH,integral_const_mul,hm.eval,
    mul_rpow (by positivity) (frac_nn _ _ _ _ _ _),frac,one_div,
    rpow_inv_rpow (integral_nonneg (dens_pos _ _ _)) hp.ne',← rpow_mul hR.le,
    sub_mul,div_mul_cancel₀ _ hp.ne',rpow_sub hR,rpow_add hR,rpow_neg hR.le]
  field_simp

theorem energy_cap (hp : 0 < p) (hR : 0 < R) (hH : 0 < H)
    (he : R^(s-dim E/p)*frac μ p s u o R ≤ H) :
    (∫ z, density p (dim E+s*p) (zoom u o hR H) z ∂(μ.restrict (ball (0:E) 1)).prod
      (μ.restrict (ball (0:E) 1))) ≤ 1 := by
  rw [zoom_seminorm μ hp s u o hR hH,div_le_one (by positivity)]
  exact rpow_le_rpow (mul_nonneg (by positivity) (frac_nn _ _ _ _ _ _)) he hp.le

end NonLocalLib.Application.E4.Gain
