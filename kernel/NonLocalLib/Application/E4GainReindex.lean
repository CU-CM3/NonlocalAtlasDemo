module

public import NonLocalLib.Application.E4GainPowerBound
public import NonLocalLib.Application.E4GainWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integrating normalized increments over all displacements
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
def pairCost (μ : Measure E) (s q r C : ℝ) :=
  (C + broad μ q (s*q) r) * price μ 2 (2*s)

theorem PowerBound.pair (h : PowerBound μ p s q D r C) (hs : 0 < s) (hs' : s < 1)
    (hu : Normal μ p (s*p) u) :
    Mass ((μ.restrict (ball (0:E) r)).prod (μ.restrict (ball (0:E) r))) (pairs s q u)
      (pairCost μ s q r C) := by
  apply window_back hu.inside.measurable
  have hc := (fee_finite μ hs hs').scale
    (add_nonneg h.size_nonneg (broad_nn μ q (s*q) h.upper))
  apply hc.slices (window_meas _ _ _ hu.inside.measurable) (window_pos _ _ _ _)
  have hz : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,ofPred_eq_eq_singleton] using (measure_singleton (μ:=μ) (0:E))
  filter_upwards [hz] with ξ hξ
  rw [window_eq,Mass.cut (track_meas _ _)]
  exact ((h.track_mass hs hu hξ).scale (fee_nn _ _)).raise (mul_comm _ _).le

omit [BorelSpace E] [NormedSpace ℝ E] [MeasurableSpace E] [Nontrivial E]
    [FiniteDimensional ℝ E] in
theorem moved_inside (h : r+‖ξ‖ ≤ R) : ball ((0:E)+ξ) r ⊆ ball (0:E) R := by
  intro x hx
  rw [zero_add,mem_ball,dist_eq_norm] at hx
  simpa using shifted_in h (show x-ξ ∈ ball (0:E) r by simpa using hx)

theorem PowerBound.both (h : PowerBound μ p s q D R C) (hs : 0 < s) (hs' : s < 1)
    (hu : Normal μ p (s*p) u) (hi : r+‖ξ‖ ≤ R) :
    let ν := μ.restrict (ball (0:E) r)
    Mass (ν.prod ν) (pairs s q (moveBy u ξ)) (pairCost μ s q R C) ∧
      Mass (ν.prod ν) (pairs s q u) (pairCost μ s q R C) := by
  have h₀ := h.pair hs hs' hu
  have h₁ := restrict_square (moved_inside hi) (pairs_nn _ _ _) h₀
  have hm := inside_move μ (0:E) ξ r
  have h₂ := h₁.pull (hm.prod hm) (pairs_meas _ _ hu.inside.measurable)
  refine ⟨h₂.replace ?_,restrict_square (ball_subset_ball
    (show r ≤ R by linarith [norm_nonneg ξ])) (pairs_nn _ _ _) h₀⟩
  filter_upwards with z
  simp only [pairs,moveBy,Prod.map_fst,Prod.map_snd,add_sub_add_right_eq_sub]

end NonLocalLib.Application.E4.Gain
