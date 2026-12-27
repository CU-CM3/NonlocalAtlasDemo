module

public import NonLocalLib.Application.E3ExcessCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Read the two moments from the oscillation iteration
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

omit [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem choose_exit (μ : Measure E) (hp : 1 < p) (σ : ℝ) :
    ∃ D ≥ (1:ℝ), allowance μ p σ ≤ D^(p-1) :=
  ((eventually_ge_atTop (1:ℝ)).and ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
    (eventually_ge_atTop (allowance μ p σ)))).exists

theorem exit_band (hR : 0 < R) (hH : 0 < H) (hD : 1 ≤ D)
    (hd : allowance μ p σ ≤ D^(p-1)) (h : Band μ p σ u o R H) :
    Control μ p σ u o R (D*H) := by
  have hD' := zero_lt_one.trans_le hD
  constructor
  · rw [volume_formula μ o hR]
    apply height_bound (pth_nn _ _) hR
    exact h.near.mono (fun _ hx => rpow_le_rpow (abs_nonneg _)
      (hx.trans (le_mul_of_one_le_left hH.le hD)) (expo_pos p).le)
  · rw [mul_rpow hD'.le hH.le]
    exact h.far.trans (mul_le_mul_of_nonneg_right hd (by positivity))

end NonLocalLib.Application.E3.Excess
