module

public import NonLocalLib.Kernel.Isotropic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular-frequency symbol of a radial first derivative

The profile may vary freely with the horizon. The only uniform information
used is support inside a shrinking ball and normalization of the second
moment. In particular an integrable first moment is unnecessary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Module Real
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {k : ℝ → ℝ} {e : E}

open Isotropic

/-- Eventual hypotheses allow any definition of the family away from zero. -/
def Shrinking (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), Profile E (K δ) ∧ ∀ r, δ ≤ r → K δ r = 0

/-- A mixed moment, also serving as the first-order Taylor term. -/
def linear (k : ℝ → ℝ) (e ξ z : E) := k ‖z‖ * (⟪e, z⟫ * ⟪ξ, z⟫)

/-- The real amplitude. The complex multiplier is i times this integral. -/
def amplitude (k : ℝ → ℝ) (e ξ : E) :=
  ∫ z : E, k ‖z‖ * (⟪e, z⟫ * sin ⟪ξ, z⟫)

theorem measurable_amplitude (hk : Measurable k) (e : E) :
    Measurable (amplitude k e) := by
  have hm : Measurable (fun p : E × E => k ‖p.2‖ * (⟪e, p.2⟫ * sin ⟪p.1, p.2⟫)) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem first_moment (h : Profile E k) (he : ‖e‖ = 1) (ξ : E) :
    (∫ z, linear k e ξ z) = ⟪e, ξ⟫ := by
  let c := ⟪e, ξ⟫
  have orth : ⟪e, ξ - c • e⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    simp [c]
  have split (z : E) :
      linear k e ξ z = linear k e (ξ - c • e) z + c * (k ‖z‖ * ⟪e, z⟫ ^ 2) := by
    simp only [linear, inner_sub_left, real_inner_smul_left]
    ring
  simp_rw [split]
  unfold linear
  rw [integral_add (h.product e (ξ - c • e)) ((h.square e).const_mul _), integral_const_mul,
    h.diagonal e he, h.cross orth, zero_add, mul_one]

theorem linear_mass (h : Profile E k) (he : ‖e‖ = 1) (ξ : E) :
    (∫ z, ‖linear k e ξ z‖) ≤ ‖ξ‖ * finrank ℝ E := by
  rw [← h.normalized, ← integral_const_mul]
  apply integral_mono (h.product _ _).norm (h.finite.const_mul _)
  intro z
  have hz := h.nonneg _ (norm_nonneg z)
  change ‖k ‖z‖ * (⟪e, z⟫ * ⟪ξ, z⟫)‖ ≤ ‖ξ‖ * (k ‖z‖ * ‖z‖ ^ 2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz, abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_real_inner_le_norm e z) (abs_real_inner_le_norm ξ z)
      (abs_nonneg _) (by positivity)) hz).trans_eq ?_
  rw [he]
  ring

theorem sinc_formula (k : ℝ → ℝ) (e ξ : E) :
    amplitude k e ξ = ∫ z, linear k e ξ z * sinc ⟪ξ, z⟫ := by
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : ⟪ξ, z⟫ = 0
  · simp [linear, hz]
  · rw [sinc_of_ne_zero hz, linear]
    field_simp

theorem integrable_sinc (h : Profile E k) (e ξ : E) :
    Integrable (fun z => linear k e ξ z * sinc ⟪ξ, z⟫) := by
  have hc : Continuous (fun z => sinc ⟪ξ, z⟫) :=
    continuous_sinc.comp (continuous_const.inner continuous_id)
  apply (h.product e ξ).mul_bdd (c := 1) hc.aestronglyMeasurable
  filter_upwards with z
  exact (Real.norm_eq_abs _).trans_le (abs_sinc_le_one _)

theorem bound (h : Profile E k) (he : ‖e‖ = 1) (ξ : E) :
    |amplitude k e ξ| ≤ ‖ξ‖ * finrank ℝ E := by
  rw [sinc_formula, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (linear_mass h he ξ))
  apply integral_mono (integrable_sinc h e ξ).norm (h.product e ξ).norm
  intro z
  change ‖linear k e ξ z * sinc ⟪ξ, z⟫‖ ≤ ‖linear k e ξ z‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_eq_abs _).trans_le (abs_sinc_le_one _))

/-- The direction of the derivative survives the mixed moment. The remainder
is controlled by continuity at zero even if the first moment diverges. -/
theorem limit {K : ℝ → ℝ → ℝ} (h : Shrinking E K) (he : ‖e‖ = 1) (ξ : E) :
    Tendsto (fun δ => amplitude (K δ) e ξ) (𝓝[>] 0) (𝓝 ⟪e, ξ⟫) := by
  let B := ‖ξ‖ * (finrank ℝ E : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hc : Continuous (fun z => sinc ⟪ξ, z⟫) :=
    continuous_sinc.comp (continuous_const.inner continuous_id)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε / (B + 1)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) t ht
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < η := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  filter_upwards [h, hδ] with δ hk hδη
  obtain ⟨hp, hs⟩ := hk
  have hi : Integrable (linear (K δ) e ξ) := hp.product e ξ
  have hdiff := (integrable_sinc hp e ξ).sub hi
  rw [dist_eq_norm, sinc_formula, ← first_moment hp he ξ, ← integral_sub
    (integrable_sinc hp e ξ) hi]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  calc
    _ ≤ ∫ z, ‖linear (K δ) e ξ z‖ * t := by
      apply integral_mono hdiff.norm (hi.norm.mul_const t)
      intro z
      change ‖linear (K δ) e ξ z * sinc ⟪ξ, z⟫ - linear (K δ) e ξ z‖ ≤ _
      by_cases hz : ‖z‖ < δ
      · have hn := hnear (show dist z 0 < η by rw [dist_zero_right]; exact hz.trans hδη)
        rw [inner_zero_right, sinc_zero, dist_eq_norm] at hn
        rw [← mul_sub_one, norm_mul]
        exact mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)
      · simp [linear, hs _ (le_of_not_gt hz)]
    _ ≤ B * t := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (linear_mass hp he ξ) ht.le
    _ < ε := by
      unfold t
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < B + 1)]
      nlinarith

end NonLocalLib.Kernel.RadialDerivative
