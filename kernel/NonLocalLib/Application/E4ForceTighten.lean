module

public import NonLocalLib.Application.E4ForceChoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Keeping the center fixed as the radius decreases
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open Gain

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Envelope.tighten (h : Envelope μ w x (precise μ u x) H δ ρ)
    (hh : Flat μ w x ρ A) (he : EqOn w u (ball x ρ))
    (hr : 0 < ρ) (hH : 0 < H) (hd : 0 < δ) (ha : 2*A ≤ H*(ρ/2)^δ) :
    Envelope μ w x (precise μ u x) H δ (ρ/2) := by
  obtain ⟨c,hc⟩ := hh
  have h₀ : ∀ᵐ y ∂μ.restrict (ball x ρ), |u y-c| ≤ A := by
    filter_upwards [hc,ae_restrict_mem measurableSet_ball] with y hy hy'
    rwa [← he hy']
  have h₁ := point_value h₀ (mem_ball_self hr)
  filter_upwards [h,(ae_restrict_iff' measurableSet_ball).mp hc] with y hy hy'
  by_cases hb : y ∈ ball x ρ
  · have h₂ := abs_sub_le (w y) c (precise μ u x)
    rw [abs_sub_comm c] at h₂
    refine (h₂.trans (show _ ≤ 2*A by linarith only [hy' hb,h₁])).trans (ha.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (half_pos hr).le (le_max_left _ _) hd.le) hH.le
  have h₂ := le_of_not_gt (mt mem_ball.mpr hb)
  rw [max_eq_right (show ρ/2 ≤ dist y x by linarith)]
  rwa [max_eq_right h₂] at hy

omit [FiniteDimensional ℝ E] in
theorem Compared.begin (hw : Compared μ p σ δ R U D o u w)
    (hx : x ∈ ball o (R/8)) (hR : 0 < R) (hU : 0 < U) (hd : 0 < δ)
    (h : Tune δ γ C D K τ P) :
    Envelope μ w x (precise μ u x) (P*(U/R^δ)) δ (R/8*τ) := by
  have h₀ : ∀ᵐ y ∂μ.restrict (ball o (R/2)), |u y-0| ≤ U := by
    filter_upwards [ae_restrict_of_ae hw.bound,ae_restrict_mem measurableSet_ball] with y hy hy'
    rwa [sub_zero,← hw.equal hy']
  have h₁ := point_value h₀ (ball_subset_ball (show R/8 ≤ R/2 by linarith) hx)
  rw [sub_zero] at h₁
  have ht := h.ratio
  have hp := h.pos
  have h₂ : 2*U ≤ P*(U/R^δ)*(R/8*τ)^δ := by
    rw [show R/8*τ = R*(τ/8) by ring, mul_rpow hR.le (by positivity)]
    exact (mul_le_mul_of_nonneg_right h.start hU.le).trans_eq (by field_simp)
  filter_upwards [hw.bound] with y hy
  refine ((abs_sub _ _).trans ((add_le_add hy h₁).trans_eq (two_mul _).symm)).trans (h₂.trans ?_)
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (le_max_left _ _) hd.le)
    (by positivity)

end NonLocalLib.Application.E4.Force
