module

public import NonLocalLib.Application.E6EulerGrid
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Approximation by finite-energy traces

Smooth compactly supported functions are dense in the trace norm.
Here their membership in the precise fractional jump space follows
from a bounded derivative, a bounded value and the radial gain.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerCore
open MeasureTheory Filter Real Topology E6Mild E6MildTests E6Conservation
open E5Tests E12Energy Set Module
open scoped NNReal ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {σ c : ℝ} {φ : E → ℝ}

theorem smooth (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hk : HasCompactSupport φ) (hd : ContDiff ℝ ∞ φ) :
    ∃ W, Lift (jumps μ σ c) φ W := by
  let a := exponent E σ
  have hg : Integrable (gain 2 a) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hd.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hd (by norm_num)
  let M := max (2*B) (L:ℝ)
  have hM : 0 ≤ M := L.coe_nonneg.trans (le_max_right _ _)
  have h₀ (x y : E) : |φ x-φ y| ≤ M*min ‖x-y‖ 1 := by
    rw [← Real.norm_eq_abs]
    rcases le_total ‖x-y‖ 1 with h|h
    · rw [min_eq_left h]
      have he := hL.dist_le_mul x y
      rw [dist_eq_norm,dist_eq_norm] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [min_eq_right h, mul_one]
    apply (norm_sub_le _ _).trans
    apply le_trans _ (le_max_left _ _)
    linarith only [hB x,hB y]
  let χ := (tsupport φ).indicator (fun _ : E => (1:ℝ))
  have hχ : Integrable χ μ :=
    (integrableOn_const (IsCompact.measure_lt_top hk).ne).integrable_indicator
      (isClosed_tsupport _).measurableSet
  have hg' := pair_int (measurable_const.indicator (isClosed_tsupport φ).measurableSet) hχ hg
  let D := fun z : E × E => ENNReal.ofReal (c*radial a (z.1-z.2))
  have hD : Measurable D := by unfold D radial; fun_prop
  have hD' : ∀ᵐ z ∂μ.prod μ, D z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm : Measurable (inc φ) :=
    (hd.continuous.measurable.comp measurable_fst).sub
      (hd.continuous.measurable.comp measurable_snd)
  have hi : MemLp (inc φ) 2 (jumps μ σ c) := by
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
      (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
    change Integrable _ ((μ.prod μ).withDensity D)
    apply (integrable_withDensity_iff_integrable_smul' hD hD').mpr
    apply (hg'.const_mul (c*M^(2:ℝ))).mono'
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    exact Eventually.of_forall fun z => by
      let r := radial a (z.1-z.2)
      let w := min ‖z.1-z.2‖ 1
      have hr : 0 ≤ r := rad_nn _ _
      have hw : 0 ≤ w := le_min (norm_nonneg _) zero_le_one
      have hn (x : E) : 0 ≤ χ x := indicator_nonneg (fun _ _ => zero_le_one) _
      simp only [ENNReal.toReal_ofNat,D,smul_eq_mul,Real.norm_eq_abs,
        ENNReal.toReal_ofReal (mul_nonneg hc.le (rad_nn _ _)),inc,gain]
      change |c*r * |φ z.1-φ z.2|^(2:ℝ)| ≤ c*M^(2:ℝ)*(r*w^(2:ℝ)*(χ z.1+χ z.2))
      rw [abs_of_nonneg (by positivity : 0 ≤ c*r * |φ z.1-φ z.2|^(2:ℝ))]
      by_cases hz : φ z.1 = φ z.2
      · rw [hz,sub_self,abs_zero,zero_rpow (by norm_num : (2:ℝ) ≠ 0),mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg (hn _) (hn _)))
      have h₁ : 1 ≤ χ z.1+χ z.2 := by
        by_cases h : φ z.1 = 0
        · have hy : φ z.2 ≠ 0 := fun hy => hz (h.trans hy.symm)
          rw [show χ z.2 = 1 from indicator_of_mem (subset_tsupport φ hy) _]
          exact le_add_of_nonneg_left (hn _)
        rw [show χ z.1 = 1 from indicator_of_mem (subset_tsupport φ h) _]
        exact le_add_of_nonneg_right (hn _)
      apply (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (abs_nonneg _) (h₀ z.1 z.2) (by norm_num : (0:ℝ) ≤ 2))
        (mul_nonneg hc.le hr)).trans
      change c*r*(M*w)^(2:ℝ) ≤ _
      rw [mul_rpow hM hw]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ r*w^(2:ℝ)) h₁) (by positivity))
      exact le_of_eq (by ring)
  exact ⟨hi.toLp _,hd.continuous.measurable,hi.coeFn_toLp⟩

#print axioms smooth

end NonLocalLib.Application.E6EulerCore
