module

public import NonLocalLib.Application.E4GainTrack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A local translation estimate and its uniform extension to the overlap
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

omit [Nontrivial E]
structure PowerBound (μ : Measure E) (p s q D r C : ℝ) : Prop where
  lower : 1/2 < r
  upper : r < 1
  positive : 0 < q
  order : s*q ≤ D
  size_nonneg : 0 ≤ C
  estimate : ∀ {u : E → ℝ}, Normal μ p (s*p) u → ∀ {ξ : E}, r+‖ξ‖ < 1 →
    Mass (μ.restrict (ball (0:E) r)) (fun x => |diff u ξ x|^q) (C*‖ξ‖^D)

def Progress (μ : Measure E) (p s q D : ℝ) : Prop :=
  ∀ {r : ℝ}, 1/2 < r → r < 1 → ∃ C, PowerBound μ p s q D r C

def broad (μ : Measure E) (q D r : ℝ) := radiusCap μ q r / (1-r)^D

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem cap_nn (μ : Measure E) (q r : ℝ) : 0 ≤ radiusCap μ q r := by
  unfold radiusCap;positivity

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem broad_nn (μ : Measure E) (q D : ℝ) (hr : r < 1) : 0 ≤ broad μ q D r :=
  div_nonneg (cap_nn _ _ _) (rpow_nonneg (sub_pos.mpr hr).le _)

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem broad_le (μ : Measure E) (q : ℝ) (hD : 0 ≤ D) (hr : r < 1) (ht : 1-r ≤ t) :
    radiusCap μ q r ≤ broad μ q D r*t^D := by
  unfold broad
  have h : 0 < 1-r := sub_pos.mpr hr
  exact le_trans (by rw [div_mul_cancel₀ _ (by positivity)]) (mul_le_mul_of_nonneg_left
    (rpow_le_rpow h.le ht hD) (div_nonneg (cap_nn μ q r) (by positivity)))

theorem PowerBound.track_mass (h : PowerBound μ p s q D r C) (hs : 0 < s)
    (hu : Normal μ p (s*p) u) (hξ : ξ ≠ 0) :
    Mass (μ.restrict (track r ξ)) (fun x => portion q (‖ξ‖^s) (diff u ξ x))
      (C + broad μ q (s*q) r) := by
  have hn := norm_pos_iff.mpr hξ
  apply standardize (rpow_pos_of_pos hn s)
  rw [← rpow_mul hn.le]
  by_cases h₁ : r+‖ξ‖ < 1
  · have h₂ := (h.estimate hu h₁).subset (fun x => by positivity) (track_sub r ξ)
    refine h₂.raise (mul_le_mul (le_add_of_nonneg_right (broad_nn _ _ _ h.upper))
      (rpow_le_rpow_of_exponent_ge hn (by linarith [h.lower]) h.order)
      (by positivity) (add_nonneg h.size_nonneg (broad_nn _ _ _ h.upper)))
  have hc := hu.coarse h.positive.le h.upper.le (track_sub r ξ)
    (fun _ hx => ball_subset_ball h.upper.le hx.2)
  refine hc.raise ((broad_le μ q (mul_pos hs h.positive).le h.upper
    (by linarith : 1-r ≤ ‖ξ‖)).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h.size_nonneg) (by positivity)

end NonLocalLib.Application.E4.Gain
