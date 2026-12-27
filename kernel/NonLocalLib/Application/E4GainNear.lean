module

public import NonLocalLib.Application.E4GainBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Comparison with nearby energy densities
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
omit [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E]
theorem near_density (hq : 0 < q) (ha : 0 ≤ a) (h : ‖x-y‖ ≤ H) (w : E → ℝ) :
    |w x-w y|^q ≤ H^a * density q a w (x,y) := by
  by_cases he : x = y
  · simp [he,density,zero_rpow hq.ne']
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hp := rpow_le_rpow hn.le h ha
  change _ ≤ H^a * (‖x-y‖^(-a)*|w x-w y|^q)
  rw [← mul_assoc,rpow_neg hn.le]
  exact le_mul_of_one_le_left (by positivity)
    (by rw [← div_eq_mul_inv];exact (one_le_div (by positivity)).mpr hp)

def spread (q a : ℝ) (ξ : E) (w : E → ℝ) (z : E × E) :=
  (2^q*(2*‖ξ‖)^a)*(density q a w (z.1+ξ,z.2)+density q a w z)

theorem spread_nn (q a : ℝ) (ξ : E) (w : E → ℝ) (z : E × E) : 0 ≤ spread q a ξ w z :=
  mul_nonneg (by positivity) (add_nonneg (dens_pos _ _ _ _) (dens_pos _ _ _ _))

theorem near_average (hq : 0 < q) (ha : 0 ≤ a) (hy : y ∈ ball x ‖ξ‖) (w : E → ℝ) :
    |diff w ξ x|^q ≤ spread q a ξ w (x,y) := by
  have hx : ‖x-y‖ < ‖ξ‖ := by simpa [mem_ball,dist_comm y x,dist_eq_norm] using hy
  have hi : ‖x+ξ-y‖ ≤ 2*‖ξ‖ := by
    rw [show x+ξ-y = x-y+ξ by abel,two_mul]
    exact (norm_add_le _ _).trans (add_le_add_left hx.le _)
  have hd : |diff w ξ x| ≤ |w (x+ξ)-w y| + |w x-w y| := by
    rw [abs_sub_comm (w x)]
    exact abs_sub_le _ _ _
  refine (E1Admissible.split_bound hq.le hd).trans ?_
  unfold spread
  rw [mul_assoc, mul_add ((2*‖ξ‖)^a)]
  exact mul_le_mul_of_nonneg_left (add_le_add (near_density hq ha hi w)
    (near_density hq ha (show ‖x-y‖ ≤ 2*‖ξ‖ by linarith [norm_nonneg ξ]) w)) (by positivity)

end NonLocalLib.Application.E4.Gain
