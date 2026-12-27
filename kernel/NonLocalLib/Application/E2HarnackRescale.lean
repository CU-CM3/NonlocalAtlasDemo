module

public import NonLocalLib.Application.E2HarnackClimb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · The exponent sp/(p−1) in the negative tail
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]
def mass (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R r : ℝ) :=
  (r/R)^(σ/(p-1)) * tailSize μ p σ (minus u) o R

omit [NormedSpace ℝ E] in
theorem double_ge (hp : 1 < p) (hs : 0 < σ) :
    1 ≤ (2:ℝ)^(σ/(p-1)) := one_le_rpow one_le_two (by have := sub_pos.mpr hp; positivity)

theorem mass_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (hR : 0 < R) (hr : 0 < r) :
    0 ≤ mass μ p σ u o R r := mul_nonneg (by positivity) (tail_nn _ _ _ _ _ hR)

theorem mass_power (hp : 1 < p) (hr : 0 < r) (hR : 0 < R) (μ : Measure E)
    (σ : ℝ) (u : E → ℝ) (o : E) :
    ((2:ℝ)^(σ/(p-1)) * mass μ p σ u o R r)^(p-1) =
      (2*r)^σ * outside μ p σ (minus u) o R := by
  unfold mass
  rw [← mul_assoc,← mul_rpow (by norm_num) (by positivity),← mul_div_assoc,
    mul_rpow (by positivity) (tail_nn _ _ _ _ _ hR),tail_power hp hR,
    ← rpow_mul (by positivity),div_mul_cancel₀ _ (sub_pos.mpr hp).ne',
    div_rpow (by positivity) hR.le]
  field_simp

theorem enable (hp : 1 < p) (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    (h : mass μ p σ u o R r ≤ H) :
    (2*r)^σ * outside μ p σ (minus u) o R ≤ (4*2^(σ/(p-1))*H)^(p-1) := by
  rw [← mass_power hp hr hR]
  apply rpow_le_rpow (mul_nonneg (by positivity) (mass_nn _ _ _ _ _ hR hr)) _
    (sub_nonneg.mpr hp.le)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end NonLocalLib.Application.E2.Harnack
