module

public import NonLocalLib.Kernel.LongitudinalSymbol
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Limit of longitudinal symbols for shrinking radial profiles

The only radial mass used in the proof is the second moment. The
integrands may be singular at zero. The family can change shape.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Longitudinal

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Module Real FourierTransform NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Kernel.L2Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e g : E}

theorem main_integral (hk : Profile E k) (e g ξ : E) :
    (∫ z, four k e g (freq ξ) (freq ξ) z) = principal e g ξ := by
  rw [principal,eq_div_iff (by positivity)]
  rw [hk.fourth,real_inner_self_eq_norm_sq]
  ring

theorem main_bound (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (ξ z : E) : ‖four k e g (freq ξ) (freq ξ) z‖ ≤
      k ‖z‖ * ‖z‖ ^ 2 * (2*π)^2 := by
  have hw := weight_pos ξ
  have hv : ‖freq ξ‖ ≤ 2 * π := by
    rw [freq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π / weight ξ)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hw]
    exact mul_le_mul_of_nonneg_left (le_weight ξ) (by positivity)
  have hp : |⟪freq ξ,z⟫| ≤ 2*π * ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have h : four k e g (freq ξ) (freq ξ) z = coefficient k e g z * ⟪freq ξ,z⟫^2 := by
    rw [four,coefficient]
    ring
  rw [h,Real.norm_eq_abs,abs_mul,abs_pow]
  refine (mul_le_mul (coefficient_bound hk he hg z)
    (pow_le_pow_left₀ (abs_nonneg _) hp 2) (sq_nonneg _)
    (hk.nonneg _ (norm_nonneg _))).trans_eq ?_
  ring

theorem symbol_limit {K : ℝ → ℝ → ℝ} (h : Shrinking E K)
    (he : ‖e‖ = 1) (hg : ‖g‖ = 1) (ξ : E) :
    Tendsto (fun δ => symbol (K δ) e g ξ) (𝓝[>] 0) (𝓝 (principal e g ξ)) := by
  let C := (finrank ℝ E : ℝ) * (2*π)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hc : Continuous (cutoffFactor ξ) :=
    (continuous_sinc.comp ((continuous_const.inner continuous_id).div_const _)).pow 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε / (C + 1)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨r,hr,hsmall⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) t ht
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
  filter_upwards [h,hδ] with δ hp hδr
  obtain ⟨hk,hs⟩ := hp
  have h₁ := summand_integrable hk he hg ξ
  have h₂ := hk.integrable_four e g (freq ξ) (freq ξ)
  rw [dist_eq_norm,symbol,← main_integral hk,← integral_sub h₁ h₂]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  calc
    _ ≤ ∫ z : E, K δ ‖z‖ * ‖z‖^2 * (2*π)^2 * t := by
      apply integral_mono (h₁.sub h₂).norm ((hk.finite.mul_const _).mul_const _)
      intro z
      dsimp only [Pi.sub_apply]
      rw [factorization,← mul_sub_one,norm_mul]
      by_cases hz : ‖z‖ < δ
      · have hq := hsmall (show dist z 0 < r by simpa using hz.trans hδr)
        rw [show cutoffFactor ξ 0 = 1 by simp [cutoffFactor],dist_eq_norm] at hq
        exact mul_le_mul (main_bound hk he hg ξ z) hq.le (norm_nonneg _)
          ((norm_nonneg _).trans (main_bound hk he hg ξ z))
      · simp [four,hs _ (le_of_not_gt hz)]
    _ = C * t := by rw [integral_mul_const,integral_mul_const,hk.normalized]
    _ < ε := by
      unfold t
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith

end NonLocalLib.Kernel.Longitudinal
