module

public import NonLocalLib.Application.F5PlaneRescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper test for the square root of distance away from the diagonal
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

theorem quarter_tangent {u v : ℝ} (hv : 0 < v) :
    u ≤ v + (u^4-v^4)/(4*v^3) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have q := mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ u^2+2*u*v+3*v^2 by
    nlinarith [sq_nonneg (u+v)])
  linarith

theorem root_test {w : H} (hw : 0 < ‖w‖) (z : H) :
    Real.sqrt ‖w+z‖ ≤ Real.sqrt ‖w‖ +
      (2*⟪w,z⟫+‖z‖^2)/(4*Real.sqrt ‖w‖^3) := by
  have e (a : H) : (Real.sqrt ‖a‖)^4 = ‖a‖^2 := by
    rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (norm_nonneg _)]
  have b := quarter_tangent (u:=Real.sqrt ‖w+z‖) (Real.sqrt_pos.mpr hw)
  simpa only [e,norm_add_sq_real,add_assoc,add_sub_cancel_left] using b

theorem root_delta {w : H} (hw : 0 < ‖w‖) (h : 0 < A) (z : H) :
    A*(Real.sqrt ‖w+z‖ - Real.sqrt ‖w‖) ≤
      A/(4*Real.sqrt ‖w‖^3) * (2*⟪w,z⟫+‖z‖^2) := by
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [root_test hw z]) h.le

omit [InnerProductSpace ℝ H] in
theorem near_drop {w : H} (hz : ‖z-w‖ < ‖w‖/16) :
    Real.sqrt ‖w+z‖ + Real.sqrt ‖w-z‖ ≤ 7/4*Real.sqrt ‖w‖ := by
  have h := norm_add_le w (z-w)
  rw [add_sub_cancel] at h
  have h₁ : Real.sqrt ‖w+z‖ ≤ 3/2*Real.sqrt ‖w‖ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    linarith [norm_add_le w z,norm_nonneg w]
  have h₂ : Real.sqrt ‖w-z‖ ≤ 1/4*Real.sqrt ‖w‖ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _),norm_sub_rev]
    linarith
  linarith

end NonLocalLib.Application.F5.Planar
