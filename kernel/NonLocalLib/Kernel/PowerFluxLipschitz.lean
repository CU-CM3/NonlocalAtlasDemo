module

public import NonLocalLib.Kernel.PowerFluxDerivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A Lipschitz bound uniform across the origin for real powers p ≥ 3
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerFlux

open Filter Topology Metric Set Real
open scoped Classical

def slopeBound (p T : ℝ) := (p-1)*T^(p-2)
def lip (p T : ℝ) := (p-1)*((p-2)*T^(p-3))

variable {p T : ℝ}

theorem dp_nonneg (hp : 3 ≤ p) (x : ℝ) : 0 ≤ dp p x :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)

theorem slope_nonneg (hp : 3 ≤ p) (ht : 0 ≤ T) : 0 ≤ slopeBound p T :=
  mul_nonneg (by linarith) (Real.rpow_nonneg ht _)

theorem lip_nonneg (hp : 3 ≤ p) (ht : 0 ≤ T) : 0 ≤ lip p T := by
  unfold lip
  exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.rpow_nonneg ht _))

theorem dp_bound (hp : 3 ≤ p) {x : ℝ} (hx : |x| ≤ T) :
    |dp p x| ≤ slopeBound p T := by
  rw [abs_of_nonneg (dp_nonneg hp _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)) (by linarith)

theorem power_bound (hp : 3 ≤ p) {x y : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |(|y|^(p-2) - |x|^(p-2))| ≤ ((p-2)*T^(p-3))*|y-x| := by
  let f := fun r : ℝ => r^(p-2)
  have hd (r : ℝ) : HasDerivAt f ((p-2)*r^(p-3)) r := by
    rw [show p-3=p-2-1 by ring]
    exact Real.hasDerivAt_rpow_const (.inr (by linarith))
  have he (r : ℝ) (hr : r ∈ Icc 0 T) : ‖deriv f r‖ ≤ (p-2)*T^(p-3) := by
    rw [(hd r).deriv,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (by linarith : 0 ≤ p-2) (Real.rpow_nonneg hr.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1 hr.2 (by linarith)) (by linarith)
  have hv := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt) he (show |x| ∈ Icc 0 T from ⟨abs_nonneg _,hx⟩)
    (show |y| ∈ Icc 0 T from ⟨abs_nonneg _,hy⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _)
    (mul_nonneg (by linarith) (Real.rpow_nonneg ((abs_nonneg x).trans hx) _)))

theorem dp_lip (hp : 3 ≤ p) {x y : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |dp p y - dp p x| ≤ lip p T * |y-x| := by
  rw [dp,dp,← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0 ≤ p-1),lip,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_bound hp hx hy) (by linarith)

end NonLocalLib.Kernel.PowerFlux
