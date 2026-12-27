module

public import NonLocalLib.Application.E3MeasureRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Concentric comparison for profiles
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

theorem shrink_profile (hh : Control μ p σ u o R H) (hp : 1 < p) (hs : 0 < σ)
    (hr : 0 < r) (hr' : r ≤ R) (hD : 0 < D) (h : R ≤ D*r)
    (hH : 0 < H) (hu : Profile μ p σ u) (hK : 0 < K) (hk : Loss μ p D K) :
    Control μ p σ u o r (K*H) := by
  have hR := hr.trans_le hr'
  constructor
  · have hi := hu.localQ o R hR
    have h₀ := (setIntegral_mono_set hi (Eventually.of_forall (pth_nn _ _))
      (Eventually.of_forall (ball_subset_ball hr' : ball o r ⊆ ball o R))).trans hh.localPart
    have h₁ := (vol_compare μ o hR hr hD h).trans
      (mul_le_mul_of_nonneg_left hk.1 (vol_pos μ o hr).le)
    rw [mul_rpow hK.le hH.le,← mul_assoc]
    exact h₀.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hq : Moment μ (expo p) u o R H := ⟨hu.measurable,hu.localQ o R hR,hh.localPart⟩
  have hl := hq.less hH (sub_pos.mpr hp) (expo_ge p)
  have hi := region (add_pos (dim_pos (E := E)) hs) hr hr' hl.1 hu.remote
  have h₀ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ r^σ)
  rw [mul_add] at h₀
  have h₁ := (mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le hr' hs.le)
    (outside_nn μ p σ u o R)).trans hh.distant
  have h₂ := hl.2
  have h₃ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ r^(-(dim E+σ))))
    (by positivity : 0 ≤ r^σ)).trans (annulus_cost μ o hR hr hD h hH.le σ p)
  rw [mul_rpow hK.le hH.le]
  refine (h₀.trans (add_le_add h₁ h₃)).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right hk.2 (by positivity)

end NonLocalLib.Application.E3.MeasureData
