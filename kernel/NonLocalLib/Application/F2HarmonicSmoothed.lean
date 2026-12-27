module

public import NonLocalLib.Application.F2HarmonicExchange
public import NonLocalLib.Application.F2HarmonicIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Distributional harmonicity gives all compact energy tests after smoothing
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E]
theorem truncated_exchange (hk : Continuous κ) (hc : HasCompactSupport κ)
    (he : ∀ x, κ (-x) = κ x)
    (hu : Measurable u) (hi : LocallyIntegrable u μ)
    (hm : Measurable η) (hj : Integrable η μ) (ht : HasCompactSupport η) (a : ℝ) :
    truncated μ a (mollify μ κ u) η = truncated μ a u (mollify μ κ η) := by
  funext ε
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (radial a z * ·)
  have h := exchange hk hc he (show Measurable (shiftDiff u z) by unfold shiftDiff;fun_prop)
    (shift_local hi z) (show Measurable (shiftDiff η z) by unfold shiftDiff;fun_prop)
    ((hj.comp_add_right z).sub hj) (shift_compact ht z)
  simp_rw [shift_smooth hk hc hi,shift_smooth hk hc hj.locallyIntegrable] at h
  exact h

theorem smoothed (hd : Distribution μ a u Ω)
    (hk : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (he : ∀ x, κ (-x) = κ x)
    (hu : Measurable u) (hi : LocallyIntegrable u μ)
    (hm : Measurable η) (hj : Integrable η μ) (ht : HasCompactSupport η)
    (hs : tsupport κ + tsupport η ⊆ Ω)
    (hf : Integrable (action 2 a (mollify μ κ u) η) (μ.prod μ)) :
    (∫ z, action 2 a (mollify μ κ u) η z ∂μ.prod μ) = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := smooth_support hc ht hj hk hs
  have hl := limit_action hf
  rw [truncated_exchange hk.continuous hc he hu hi hm hj ht] at hl
  exact tendsto_nhds_unique hl (hd _ h₀ h₁ h₂)

#print axioms smoothed

end NonLocalLib.Application.F2.Harmonic
