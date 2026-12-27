module

public import NonLocalLib.Application.F5PlaneDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing scale in affine contacts and truncated integrals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

def zoom (C R : ℝ) (f : H → ℝ) (x : H) := C * f (R • x)

theorem Above.transfer (hc : 0 < C) (hr : 0 < R) (h : Above (zoom C R f) x v A) :
    Above f (R • x) ((C⁻¹*R⁻¹) • v) (C⁻¹*A*(R⁻¹)^2) := by
  have sm : Tendsto (fun w : H => R⁻¹ • w) (𝓝 (0:H)) (𝓝 0) := by
    have hc' : Continuous (fun w : H => R⁻¹ • w) := by fun_prop
    simpa only [smul_zero] using hc'.tendsto (0:H)
  filter_upwards [sm.eventually h] with w hw
  simp only [zoom,smul_add,smul_inv_smul₀ hr.ne',real_inner_smul_right,
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)] at hw
  rw [real_inner_smul_left]
  have b := mul_le_mul_of_nonneg_left hw (inv_pos.mpr hc).le
  simp only [inv_mul_cancel_left₀ hc.ne'] at b
  rw [mul_add,mul_add,inv_mul_cancel_left₀ hc.ne'] at b
  linarith

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem tail_zoom (hr : 0 < R) (s t C : ℝ) (f : H → ℝ) (x : H) :
    tail s t (zoom C R f) x =
      (C / R^exponent H s * (R^Module.finrank ℝ H)⁻¹) * tail s (R*t) f (R • x) := by
  let G (w : H) := second f (R • x) w * weight s (R*t) w
  have eq (w : H) :
      second (zoom C R f) x w * weight s t w = (C / R^exponent H s)*G (R • w) := by
    simp only [G,second,zoom,weight_smul hr,smul_add,smul_sub]
    have hp : 0 < R^exponent H s := by positivity
    field_simp
  unfold tail
  simp_rw [eq]
  rw [integral_const_mul,(volume : Measure H).integral_comp_smul_of_nonneg G R (hR:=hr.le),
    smul_eq_mul,← mul_assoc]

end NonLocalLib.Application.F5.Planar
