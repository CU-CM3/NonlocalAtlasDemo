module

public import NonLocalLib.Application.E4ForceThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The comparison error in the essential supremum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
def allowanceAt (L δ : ℝ) := L*2^δ/(1-(1/2:ℝ)^δ)

theorem ratio_small (hd : 0 < δ) : (1/2:ℝ)^δ < 1 :=
  rpow_lt_one (by norm_num) (by norm_num) hd

theorem allowance_pos (hl : 0 < L) (hd : 0 < δ) : 0 < allowanceAt L δ :=
  div_pos (by positivity) (sub_pos.mpr (ratio_small hd))

theorem cover_ball (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hr : 0 < r) :
    μ.real (ball o r) ≤ capacity μ (2*r) := by
  rw [volume_formula μ o hr,capacity,mul_rpow two_pos.le hr.le,le_div_iff₀ two_pos]
  have hh : (2:ℝ) ≤ 2^(dim E) := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (dim_one (E:=E))
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (unit_pos μ).le)

theorem Levels.bound (hw : Levels μ p σ b F G (ball o r) w)
    (h : Budget p σ (dim E) b δ R F G A)
    (hp : 1 < p) (hs : 0 < σ) (hd : 0 < δ) (hr : 0 < r)
    (hR : 2*r ≤ R) (hl : 0 < L) (hj : Jump μ p L) :
    ∀ᵐ x ∂μ.restrict (ball o r), |w x| ≤ allowanceAt L δ*A*r^δ := by
  have hr' := mul_pos two_pos hr
  have h₀ := hw.chain h hp hs hr' hR hl hj (cover_ball μ o hr)
  apply vanish hw.domain hw.finite hw.meas (mass_pos (dim E)) (mass_lt dim_pos)
    (C:=capacity μ (2*r))
  intro i
  refine (mass_mono μ hw.finite w ?_).trans (h₀ i)
  have h₁ := h.pos
  refine (threshold_le (by positivity) (by positivity) (ratio_small hd) i).trans_eq ?_
  rw [allowanceAt,mul_rpow two_pos.le hr.le]
  ring

#print axioms Levels.bound

end NonLocalLib.Application.E4.Force
