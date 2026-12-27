module

public import NonLocalLib.Application.E4GainPay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Higher energy on the inner square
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
omit [BorelSpace E] in
theorem earn (hp : 2 ≤ p) (hβ : 1 ≤ β) (he : p-2+β = q)
    (hH : 0 < H) (hg : 0 < g) (hg' : g ≤ 1) (hφ : Ramp 0 r g φ)
    (hx : |u x-v x| ≤ 2) (hy : |u y-v y| ≤ 2) (s : ℝ) :
    let B := ball (0:E) (r-2*g)
    (B ×ˢ B).indicator (density (q+1) (dim E+s*p) (u-v)) (x,y) ≤
      2^(q+1)*(core p (dim E+s*p) β u v φ (x,y) +
        cost p g * H^β * totalFee s q H u v (x,y)) := by
  intro B
  by_cases h : (x,y) ∈ B ×ˢ B
  · rw [indicator_of_mem h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (cost_nn hp g) (rpow_nonneg hH.le β))
        (total_nn s q hH.le u v (x,y)))) (by positivity))
    have hc := uncut (a := u x-u y) (b := v x-v y) (v := u x-v x) (w := u y-v y)
      hp hβ (by ring)
    rw [show p-1+β = q+1 by linarith] at hc
    rw [core_pair,hφ.inner x h.1,hφ.inner y h.2,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (rad_nn _ _)
  rw [indicator_of_notMem h]
  exact mul_nonneg (by positivity) (pay hp hβ he hH hg hg' hφ hx hy s)

end NonLocalLib.Application.E4.Gain
