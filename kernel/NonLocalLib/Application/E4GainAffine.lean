module

public import NonLocalLib.Application.E4GainUnit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The space and amplitude rescalings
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

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
def chart (o : E) (hR : 0 < R) : E ≃ₜ E where
  toFun x := o + R • x
  invFun y := R⁻¹ • (y-o)
  left_inv := by intro x; simp only [add_sub_cancel_left,inv_smul_smul₀ hR.ne']
  right_inv := by intro y; simp only [smul_inv_smul₀ hR.ne',add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem chart_zero (o : E) (hR : 0 < R) : chart o hR 0 = o := by
  change o + R • (0:E) = o
  simp

theorem chart_dist (o : E) (hR : 0 < R) (x y : E) :
    dist (chart o hR x) (chart o hR y) = R*dist x y := by
  change dist (o+R • x) (o+R • y) = _
  rw [dist_add_left,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hR.le]

theorem chart_ball (o : E) (hR : 0 < R) (x : E) (r : ℝ) :
    chart o hR ⁻¹' ball (chart o hR x) (R*r) = ball x r := by
  ext y
  rw [mem_preimage,mem_ball,mem_ball,chart_dist,mul_lt_mul_iff_right₀ hR]

theorem chart_one (o : E) (hR : 0 < R) :
    chart o hR ⁻¹' ball o R = ball 0 1 := by
  simpa only [chart_zero,mul_one] using chart_ball o hR 0 1

theorem chart_inv (o : E) (hR : 0 < R) :
    (chart o hR).symm = chart (R⁻¹ • -o) (inv_pos.mpr hR) := by
  ext y
  change R⁻¹ • (y-o) = R⁻¹ • -o + R⁻¹ • y
  rw [sub_eq_add_neg,smul_add,add_comm]

theorem chart_rad (o : E) (hR : 0 < R) (a : ℝ) (x y : E) :
    radial a (x-y) = R^a*radial a (chart o hR x-chart o hR y) := by
  unfold radial
  rw [← dist_eq_norm,← dist_eq_norm,chart_dist,mul_rpow hR.le dist_nonneg,
    rpow_neg hR.le,mul_inv_cancel_left₀ (by positivity)]

def zoom (u : E → ℝ) (o : E) (hR : 0 < R) (H : ℝ) (x : E) := u (chart o hR x) / H

end NonLocalLib.Application.E4.Gain
