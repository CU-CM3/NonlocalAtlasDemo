module

public import NonLocalLib.Application.A7BallEven
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The weighted norm detects every nonzero remainder
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f : Space → ℝ} {a : ℝ}

theorem power_int (hf : MemLp f 2 μ) : Integrable (fun x => q x^2 * f x^2) μ :=
  weight_int hf.integrable_sq (q_cont.pow 2)

theorem power_split (hf : MemLp f 2 μ) :
    power (evenPart f) + power (oddPart f) = power f := by
  have hh := power_int hf
  have hs : Integrable (fun x => q (-x)^2*f (-x)^2) μ :=
    reflection.integrable_comp_of_integrable hh
  rw [power,power,power,← integral_add (power_int (even_mem hf)) (power_int (odd_mem hf))]
  calc
    _ = ∫ x, (q x^2*f x^2 + q (-x)^2*f (-x)^2)/2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [q_neg,evenPart,oddPart]
      ring
    _ = _ := by rw [integral_div,integral_add hh hs,reflect_int (fun x => q x^2*f x^2),add_self_div_two]

theorem power_zero (hf : MemLp f 2 μ) (h : power f ≤ 0) : f =ᵐ[μ] 0 := by
  have he : (∫ x, (q x*f x)^2 ∂μ) = 0 := by
    simp_rw [mul_pow]
    exact le_antisymm h (power_nonneg f)
  have hh := zero_of_square (weight_mem hf q_cont) he
  filter_upwards [hh,regular] with x hx hy
  exact (mul_eq_zero.mp hx).resolve_left hy.1.ne'

theorem power_le (ha : 0 ≤ a) (hf : MemLp f 2 μ) :
    power f ≤ ∫ x, D a x*f x^2 ∂μ := by
  apply integral_mono_ae (power_int hf) (weight_int hf.integrable_sq (D_cont a))
  filter_upwards with x
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [D,mul_add,sq]
  exact le_add_of_nonneg_right (mul_nonneg (q_nonneg _) ha)

end NonLocalLib.Application.A7.Threshold
