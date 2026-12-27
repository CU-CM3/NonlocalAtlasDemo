module

public import NonLocalLib.Application.E4GainSpread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The translation inequality with a fixed fractional kernel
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
def avgPrice (μ : Measure E) (q σ : ℝ) :=
  (unitVol μ)⁻¹ * (2^q*2^(dim E+σ))*2

omit [BorelSpace E] [Nontrivial E] in
theorem avgPrice_pos (μ : Measure E) [μ.IsAddHaarMeasure] (q σ : ℝ) : 0 < avgPrice μ q σ := by
  have h := unit_pos μ
  unfold avgPrice;positivity

theorem average (hq : 0 < q) (ha : 0 ≤ dim E+σ)
    (hξ : ξ ≠ 0) (hi : r+‖ξ‖ ≤ R) (hw : Measurable w)
    (h : Mass ((μ.restrict (ball (0:E) R)).prod (μ.restrict (ball (0:E) R)))
      (density q (dim E+σ) w) C) :
    Mass (μ.restrict (ball (0:E) r)) (fun x => |diff w ξ x|^q) (avgPrice μ q σ*C*‖ξ‖^σ) := by
  have hh := spread_mass hi hw h
  let ν := μ.restrict (ball (0:E) r)
  let τ := μ.restrict (ball (0:E) R)
  let F := spread q (dim E+σ) ξ w
  let V := unitVol μ*‖ξ‖^(dim E)
  have h₀ := unit_pos μ
  have hn := norm_pos_iff.mpr hξ
  have hv : 0 < V := by unfold V;positivity
  have hj : Mass ν (fun x => ∫ y, F (x,y) ∂τ)
      ((2^q*(2*‖ξ‖)^(dim E+σ))*(C+C)) :=
    ⟨hh.finite.integral_prod_left,(integral_prod _ hh.finite).symm.trans_le hh.bound⟩
  refine ((hj.scale (inv_nonneg.mpr hv.le)).smaller (moment_meas (diff_meas hw _) _)
    (fun x => by positivity) ?_).raise ?_
  · filter_upwards [ae_restrict_mem (μ:=μ) (show MeasurableSet (ball (0:E) r)
      from measurableSet_ball),hh.finite.prod_right_ae] with x hx hs
    exact (le_inv_mul_iff₀ hv).mpr (average_fiber hq ha hξ hi hx hs)
  apply le_of_eq
  unfold avgPrice V
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn.le,rpow_add hn]
  field_simp
  ring

#print axioms average

end NonLocalLib.Application.E4.Gain
