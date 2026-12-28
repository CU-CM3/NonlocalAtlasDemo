module

public import NonLocalLib.Application.G8VoidsVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic radii with summable coverage errors
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d k n : ℕ} {K : ℝ}

def c₀ := log 2 / 8
def fraction (k : ℕ) := c₀ * (k:ℝ) / (2:ℝ)^k
def rad (d : ℕ) (K : ℝ) (k : ℕ) := (fraction k / K) ^ (d:ℝ)⁻¹
def ratio := exp (4*c₀) / 2

theorem pos : 0 < c₀ := div_pos (log_pos (by norm_num)) (by norm_num)

theorem fraction_nonneg (k : ℕ) : 0 ≤ fraction k :=
  div_nonneg (mul_nonneg pos.le (by positivity)) (by positivity)

theorem rad_pos (hK : 0 < K) (hk : 0 < k) : 0 < rad d K k :=
  rpow_pos_of_pos (div_pos (div_pos (mul_pos pos (by positivity))
    (by positivity)) hK) _

theorem rad_pow (hd : d ≠ 0) (hK : 0 < K) (k : ℕ) :
    rad d K k ^ d = fraction k / K :=
  rpow_inv_natCast_pow (div_nonneg (fraction_nonneg k) hK.le) hd

theorem small : Tendsto fraction atTop (𝓝 0) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := (2:ℝ)⁻¹) (by norm_num)
  unfold fraction
  simpa only [pow_one,inv_pow,← div_eq_mul_inv,mul_div_assoc,mul_zero]
    using h.tendsto_atTop_zero.const_mul c₀

theorem geometric : Summable fun k : ℕ => (k:ℝ) * ratio^k := by
  have hr : ‖ratio‖ < 1 := by
    rw [Real.norm_eq_abs,ratio,abs_of_pos (by positivity),div_lt_iff₀ (by norm_num),one_mul,
      ← lt_log_iff_exp_lt (by norm_num)]
    unfold c₀
    linarith only [log_pos (show (1:ℝ) < 2 by norm_num)]
  simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr

theorem chance_eq (hd : d ≠ 0) (hK : 0 < K) (k : ℕ) :
    K * (2*rad d K k)^d / exp (((2^k:ℕ):ℝ) * -(2*(K*rad d K k ^ d)))^2 =
      (2^d*c₀) * ((k:ℝ)*ratio^k) := by
  rw [mul_pow,rad_pow hd hK, mul_div_cancel₀ _ hK.ne']
  push_cast
  rw [show (2:ℝ)^k * -(2*fraction k) = -((k:ℝ) * (2*c₀)) by
    rw [fraction]; field_simp,exp_neg,inv_pow,div_inv_eq_mul,sq,← exp_add]
  rw [fraction,ratio,div_pow,← exp_natCast_mul,
    show (k:ℝ) * (2*c₀) + k * (2*c₀) = k * (4*c₀) by ring]
  field_simp

end NonLocalLib.Application.G8.Voids
