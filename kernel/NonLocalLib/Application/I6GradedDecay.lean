module

public import NonLocalLib.Application.I6GradedTraceGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential tail from the heat representation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


variable {c t : ℝ}

theorem phase_bound (hm : c^2 ≤ m) (ht : 0 < t) :
    -t + -(m*y^2/4) / t ≤ -(2⁻¹ * t) + -(c*y/2) := by
  rw [← le_sub_iff_add_le',div_le_iff₀ ht]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg y),
    sq_nonneg (t-c*y/2), sq_nonneg (c*y)]

theorem kernel_below (hs : s ∈ Ioo (0:ℝ) 1) (hm : c^2 ≤ m) (ht : 0 < t) :
    kernel s (m*y^2/4) t ≤ Real.exp (-(c*y/2)) * weight s ((2:ℝ)⁻¹*t) := by
  have h := Real.exp_le_exp.mpr (phase_bound (y:=y) hm ht)
  rw [Real.exp_add,Real.exp_add] at h
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2:ℝ)⁻¹*t)
    (by linarith : (2:ℝ)⁻¹*t ≤ t) (sub_nonpos.mpr hs.2.le)
  unfold kernel weight
  rw [mul_right_comm,← mul_assoc,mul_comm (Real.exp (-(c*y/2)))]
  exact mul_le_mul h hp (by positivity) (by positivity)

theorem exponential_mode (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hm : c^2 ≤ m) : mode s m y ≤ 2 * Real.exp (-(c*y/2)) := by
  have hm' := (sq_pos_of_pos hc).trans_le hm
  have eq := integral_comp_mul_left_Ioi (weight s) 0 (by norm_num : 0 < (2:ℝ)⁻¹)
  have hx : (∫ t in Ioi (0:ℝ), weight s t) = Real.Gamma s :=
    (Real.Gamma_eq_integral hs.1).symm
  rw [mul_zero,inv_inv,smul_eq_mul,hx] at eq
  have hI : IntegrableOn (fun t => weight s ((2:ℝ)⁻¹*t)) (Ioi 0) volume := by
    by_contra hn
    rw [integral_undef hn] at eq
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (Real.Gamma_pos_of_pos hs.1)).ne eq
  have hK := kernel_integrable hs.1 (show 0 ≤ m*y^2/4 by positivity)
  have h := integral_mono_ae hK (hI.const_mul (Real.exp (-(c*y/2))))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => kernel_below (y:=y) hs hm ht)
  rw [integral_const_mul, eq] at h
  rw [mode,profile,div_le_iff₀ (Real.Gamma_pos_of_pos hs.1)]
  exact h.trans_eq (by ring)

theorem exponential_trace (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hm : c^2 ≤ m)
    (hY : 0 ≤ Y) :
    |1 / m^s - value s m Y 0| ≤ (2 / (c^2)^s) * Real.exp (-(c*Y/2)) := by
  have hp := sq_pos_of_pos hc
  have h := trace_difference hs (hp.trans_le hm) hY
  rw [abs_of_nonneg h.1, div_mul_eq_mul_div]
  exact h.2.trans (div_le_div₀ (by positivity) (exponential_mode hs hc hm)
    (Real.rpow_pos_of_pos hp _) (Real.rpow_le_rpow hp.le hm hs.1.le))

#print axioms exponential_trace

end NonLocalLib.Application.I6.Graded
