module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial modes of the weighted extension

Use an elementary Gamma integral to construct the solution of the
one-dimensional extension equation for each positive eigenvalue. The
derivative interchanges s and 1−s by inverting the integration variable.
No special-function asymptotic formula is an input.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology

namespace NonLocalLib.Kernel.Extension

variable {s a t : ℝ}

def weight (s t : ℝ) := Real.exp (-t) * t ^ (s - 1)
def kernel (s a t : ℝ) := weight s t * Real.exp (-a / t)
def profile (s a : ℝ) := (∫ t in Ioi (0 : ℝ), kernel s a t) / Real.Gamma s

theorem weight_integrable (hs : 0 < s) : IntegrableOn (weight s) (Ioi 0) :=
  Real.GammaIntegral_convergent hs

theorem weight_pos (s : ℝ) (ht : 0 < t) : 0 < weight s t :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)

theorem kernel_meas (s a : ℝ) : Measurable (kernel s a) := by
  unfold kernel weight
  fun_prop

theorem kernel_bound (s : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    ‖kernel s a t‖ ≤ weight s t := by
  unfold kernel
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos s ht).le (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (weight_pos s ht).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht.le))

theorem kernel_integrable (hs : 0 < s) (ha : 0 ≤ a) :
    IntegrableOn (kernel s a) (Ioi 0) := by
  apply (weight_integrable hs).mono' (kernel_meas s a).aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => kernel_bound s ha ht

theorem profile_nonneg (hs : 0 < s) (a : ℝ) : 0 ≤ profile s a := by
  apply div_nonneg _ (Real.Gamma_pos_of_pos hs).le
  apply integral_nonneg_of_ae
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    mul_nonneg (weight_pos s ht).le (Real.exp_pos _).le

theorem profile_le (hs : 0 < s) (ha : 0 ≤ a) : profile s a ≤ 1 := by
  rw [profile, div_le_iff₀ (Real.Gamma_pos_of_pos hs), one_mul, Real.Gamma_eq_integral hs]
  apply integral_mono_ae (kernel_integrable hs ha) (weight_integrable hs)
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    (le_abs_self _).trans (kernel_bound s ha ht)

theorem profile_zero (hs : 0 < s) : Tendsto (profile s) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun a => ∫ t in Ioi (0 : ℝ), kernel s a t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), weight s t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (weight s)
      (Eventually.of_forall fun a => (kernel_meas s a).aestronglyMeasurable) ?_
      (weight_integrable hs) ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        kernel_bound s (mem_Ioi.mp ha).le ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have lim : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [neg_zero, zero_div, Real.exp_zero, mul_one, kernel] using
        ((lim.neg.div_const t).rexp.const_mul (weight s t))
  rw [show (∫ t in Ioi (0 : ℝ), weight s t) = Real.Gamma s from
    (Real.Gamma_eq_integral hs).symm] at h
  unfold profile
  simpa only [div_self (Real.Gamma_pos_of_pos hs).ne'] using h.div_const (Real.Gamma s)

theorem profile_top (hs : 0 < s) : Tendsto (profile s) atTop (𝓝 0) := by
  have h : Tendsto (fun a => ∫ t in Ioi (0 : ℝ), kernel s a t) atTop
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (weight s)
      (Eventually.of_forall fun a => (kernel_meas s a).aestronglyMeasurable) ?_
      (weight_integrable hs) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => kernel_bound s ha ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have lim : Tendsto (fun a : ℝ => -a / t) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_div_const (mem_Ioi.mp ht)
      simpa only [mul_zero, kernel, Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp lim).const_mul (weight s t)
  rw [integral_zero] at h
  unfold profile
  simpa only [zero_div] using h.div_const (Real.Gamma s)

def slope (s a t : ℝ) := -(kernel s a t / t)

theorem kernel_derivative (s a t : ℝ) :
    HasDerivAt (fun x => kernel s x t) (slope s a t) a := by
  convert (((hasDerivAt_id' a).neg.div_const t).exp.const_mul (weight s t)) using 1
  · rfl
  simp only [slope, kernel, Pi.neg_apply]
  ring

theorem derivative_bound (s : ℝ) (ha : 0 < a) (ht : 0 < t)
    {x : ℝ} (hx : a / 2 < x) : ‖slope s x t‖ ≤ weight s t / (a / 2) := by
  have he : a / 2 / t ≤ Real.exp (x / t) :=
    (div_le_div_of_nonneg_right hx.le ht.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hb : Real.exp (-x / t) / t ≤ (1 : ℝ) / (a / 2) := by
    rw [neg_div, Real.exp_neg, div_le_div_iff₀ ht (half_pos ha), one_mul,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ ht).mp he
  rw [slope, norm_neg, kernel, Real.norm_of_nonneg
    (div_nonneg (mul_nonneg (weight_pos s ht).le (Real.exp_pos _).le) ht.le),
    mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hb (weight_pos s ht).le).trans_eq (by ring)

theorem differentiate (hs : 0 < s) (ha : 0 < a) :
    HasDerivAt (fun x => ∫ t in Ioi (0 : ℝ), kernel s x t)
      (∫ t in Ioi (0 : ℝ), slope s a t) a := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel s) (F' := slope s) (Ioi_mem_nhds (half_lt_self ha))
    (Eventually.of_forall fun x => (kernel_meas s x).aestronglyMeasurable)
    (kernel_integrable hs ha.le) ((kernel_meas s a).div measurable_id).neg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht x hx => derivative_bound s ha ht hx)
    ((weight_integrable hs).div_const (a / 2))
    (Eventually.of_forall fun t x _ => kernel_derivative s x t)).2

/-- Invert the Gamma variable after scaling by a. This identity is
valid even before one identifies the result with a Bessel function. -/
theorem invert_slope (s : ℝ) (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), slope s a t) =
      -(a ^ (s - 1)) * ∫ t in Ioi (0 : ℝ), kernel (1 - s) a t := by
  have sub := integral_comp_mul_left_Ioi' (slope s a) 0 ha
  rw [mul_zero, smul_eq_mul] at sub
  rw [← sub, ← integral_comp_rpow_Ioi (fun x => slope s a (a * x))
    (by norm_num : (-1 : ℝ) ≠ 0), ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  have power : t ^ ((-1 : ℝ) - 1) = (t ^ 2)⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_two]
  have first : (a * t⁻¹) ^ (s - 1) = a ^ (s - 1) * t ^ (1 - s) := by
    rw [Real.mul_rpow ha.le (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, neg_sub]
  have second : t ^ (1 - s - 1) = t ^ (1 - s) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have div : -a / (a * t⁻¹) = -t := by field_simp
  simp only [smul_eq_mul, power, Real.rpow_neg_one, abs_neg, abs_one, slope, kernel,
    weight, first, second, div]
  rw [show -(a * t⁻¹) = -a / t by ring]
  field_simp

theorem profile_deriv (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) :
    HasDerivAt (profile s)
      (-a ^ (s - 1) * (Real.Gamma (1 - s) / Real.Gamma s) * profile (1 - s) a) a := by
  have g := Real.Gamma_pos_of_pos (sub_pos.mpr hs')
  have h := (differentiate hs ha).div_const (Real.Gamma s)
  rw [invert_slope s ha] at h
  unfold profile
  convert h using 1
  field_simp

end NonLocalLib.Kernel.Extension
