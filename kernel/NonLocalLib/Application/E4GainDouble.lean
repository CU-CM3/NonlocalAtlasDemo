module

public import NonLocalLib.Application.E4GainContract
public import NonLocalLib.Application.E4GainStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The dyadic descent step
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
omit [BorelSpace E] [MeasurableSpace E] in
theorem twice_norm (ξ : E) : ‖ξ+ξ‖ = 2*‖ξ‖ := by
  rw [← two_smul ℝ ξ,norm_smul,Real.norm_of_nonneg two_pos.le]

omit [NormedSpace ℝ E] in
theorem double_step (hq : 0 < q) (he : 0 < ε) (hw : Measurable w)
    (hd : Mass μ (fun x => |diff w (ξ+ξ) x|^q) (A*(2*‖ξ‖)^D))
    (ht : Mass μ (fun x => |diff (diff w ξ) ξ x|^q) (C*‖ξ‖^D))
    (hi : twist q ε * 2^D*A + twist q ε⁻¹*C ≤ A) :
    Mass μ (fun x => |diff w ξ x|^q) (A*‖ξ‖^D) := by
  have hl := (hd.scale (twist_nn q he.le)).add (ht.scale (twist_nn q (inv_nonneg.mpr he.le)))
  refine (hl.smaller (moment_meas (diff_meas hw _) _)
    (fun x => by positivity) ?_).raise ?_
  · filter_upwards with x
    exact dyadic_split hq he (by simp only [diff,add_assoc];ring)
  rw [mul_rpow two_pos.le (norm_nonneg _)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hi (by positivity))

end NonLocalLib.Application.E4.Gain
