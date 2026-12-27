module

public import NonLocalLib.Application.E4BoundInside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The absolute exterior tail at its prescribed radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

def far (p a : ℝ) (u : E → ℝ) (o y : E) := radial a (o-y) * |u y|^(p-1)

def outside (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (ρ : ℝ) :=
  ∫ y in (ball o ρ)ᶜ, far p (dim E+σ) u o y ∂μ

def tailSize (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (ρ : ℝ) :=
  (ρ^σ * outside μ p σ u o ρ)^((p-1)⁻¹)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem far_nn (p a : ℝ) (u : E → ℝ) (o y : E) : 0 ≤ far p a u o y :=
  mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem outside_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (ρ : ℝ) :
    0 ≤ outside μ p σ u o ρ := integral_nonneg (far_nn _ _ _ _)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem tail_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (hρ : 0 < ρ) :
    0 ≤ tailSize μ p σ u o ρ :=
  rpow_nonneg (mul_nonneg (by positivity) (outside_nn _ _ _ _ _ _)) _

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem tail_power (hp : 1 < p) (hρ : 0 < ρ) (μ : Measure E) (σ : ℝ)
    (u : E → ℝ) (o : E) :
    tailSize μ p σ u o ρ ^ (p-1) = ρ^σ * outside μ p σ u o ρ :=
  rpow_inv_rpow (mul_nonneg (by positivity) (outside_nn _ _ _ _ _ _)) (sub_pos.mpr hp).ne'

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem far_control (ha : 0 ≤ a) (hρ : 0 < ρ) (hy : y ∉ ball o ρ) (u : E → ℝ) (p : ℝ) :
    far p a u o y ≤ ((ρ⁻¹)^a + (1+‖o‖/ρ)^a) * weightAt p a u y := by
  have hd : ρ ≤ ‖o-y‖ := by simpa [mem_ball,dist_comm y o,dist_eq_norm] using hy
  have he := hρ.trans_le hd
  have h₁ : 1 ≤ ρ⁻¹ * ‖o-y‖ := (one_le_inv_mul₀ hρ).mpr hd
  have h₂ : ‖y‖ ≤ (1+‖o‖/ρ) * ‖o-y‖ := by
    have h : ‖o‖ ≤ ‖o‖/ρ * ‖o-y‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    have h' := norm_sub_le o (o-y)
    rw [sub_sub_cancel] at h'
    linarith
  have h₃ := add_le_add (rpow_le_rpow zero_le_one h₁ ha)
    (rpow_le_rpow (norm_nonneg _) h₂ ha)
  rw [one_rpow,mul_rpow (by positivity) he.le,mul_rpow (by positivity) he.le,← add_mul] at h₃
  rw [far,radial,rpow_neg he.le,weightAt,mul_comm _ (|u y|^_),← div_eq_mul_inv,
    ← mul_div_assoc, mul_comm _ (|u y|^_),div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem far_integrable (ha : 0 ≤ a) (hρ : 0 < ρ) (hu : Measurable u)
    (h : InTail μ p a u) (o : E) : Integrable (far p a u o) (μ.restrict (ball o ρ)ᶜ) := by
  have hm : Measurable (far p a u o) := by unfold far radial; fun_prop
  apply (h.2.restrict.const_mul ((ρ⁻¹)^a + (1+‖o‖/ρ)^a)).mono_nonneg
    hm.aestronglyMeasurable (Eventually.of_forall (far_nn _ _ _ _))
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  exact far_control ha hρ hy u p

end NonLocalLib.Application.E4.Bound
