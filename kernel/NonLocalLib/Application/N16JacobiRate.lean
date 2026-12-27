module

public import NonLocalLib.Application.N16JacobiDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic derivative of a truncated ray
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

def rate (s t b y : ℝ) := (t^s*y^(2*s) - posPow s (quad t b y))/y

theorem resp_inv_deriv (hs : 0 < s) (ht : 0 < t) (b : ℝ) (hy : 0 < y) :
    HasDerivAt (fun x => response s s t b x⁻¹) (rate s t b y) y := by
  have h := (response_deriv hs hs t b (inv_pos.mpr hy)).comp y ((hasDerivAt_id' y).inv hy.ne')
  convert h using 1
  · rfl
  rw [rate,← ray_inv s t b ht hy]
  ring

theorem grows (ht : 0 < t) :
    Tendsto (fun x : ℝ => t*x^2) atTop atTop :=
  (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ))).const_mul_atTop ht

theorem rate_zero (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (b : ℝ) :
    Tendsto (rate s t b) atTop (𝓝 0) := by
  have hh := ((decay hl).comp (grows ht)).mul_const (2*|b|+1)
  rw [zero_mul] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hh
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hp := one_pos.trans_le hy
  have h := sublinear hs hl (show 0 < t*y^2 by positivity) (quad t b y)
  have h₁ : |t*y^2-quad t b y| ≤ (2*|b|+1)*y := by
    rw [quad,abs_le]
    constructor <;> nlinarith [le_abs_self b,neg_le_abs b]
  rw [Real.mul_rpow ht.le (sq_nonneg _),scale_sq _ hp] at h
  simp only [Function.comp_apply,rate,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

theorem resp_drift (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (b c : ℝ) :
    Tendsto (fun x => response s s t b (shift c x)⁻¹ - response s s t b x⁻¹) atTop (𝓝 0) := by
  exact drift (F:=fun x => response s s t b x⁻¹) (fun _ => resp_inv_deriv hs ht b)
    (rate_zero hs hl ht b) (shift_atTop c)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => shift_dist c hx)

end NonLocalLib.Application.N16.Jacobi
