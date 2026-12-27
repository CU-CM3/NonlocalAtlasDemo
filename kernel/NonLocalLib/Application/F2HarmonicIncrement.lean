module

public import NonLocalLib.Application.F2HarmonicLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Commuting translation differences with smoothing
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
def shiftDiff (u : E → ℝ) (z x : E) := u (x+z) - u x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shift_local (hi : LocallyIntegrable u μ) (z : E) :
    LocallyIntegrable (shiftDiff u z) μ := by
  have h : LocallyIntegrable (u ∘ Homeomorph.addRight z) μ := by
    rw [← locallyIntegrable_map_homeomorph]
    have he : Measure.map (Homeomorph.addRight z) μ = μ :=
      (measurePreserving_add_right μ z).map_eq
    rwa [he]
  exact h.sub hi

omit [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shift_compact (ht : HasCompactSupport η) (z : E) :
    HasCompactSupport (shiftDiff η z) :=
  (ht.comp_homeomorph (Homeomorph.addRight z)).sub ht

theorem shift_smooth (hk : Continuous κ) (hc : HasCompactSupport κ)
    (hi : LocallyIntegrable u μ) (z x : E) :
    mollify μ κ (shiftDiff u z) x = mollify μ κ u (x+z) - mollify μ κ u x := by
  have hj (w : E) : Integrable (fun y => κ y*u (w-y)) μ :=
    (hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hk hi w).integrable
  change (∫ y, κ y*(u (x-y+z)-u (x-y)) ∂μ) =
    (∫ y, κ y*u (x+z-y) ∂μ) - ∫ y, κ y*u (x-y) ∂μ
  rw [← integral_sub (hj _) (hj _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [sub_add_eq_add_sub,mul_sub]

end NonLocalLib.Application.F2.Harmonic
