module

public import NonLocalLib.Application.S12InterpolationRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Remainders of the centered first and second differences

The terms of even order cancel in the odd difference and
those of odd order cancel in the second difference.
The bounds are uniform over the whole space and hold
before either continuous or atomic integration.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

omit [DecidableEq ι] in
theorem contract_bound {f : ι → ℝ} (b : ∀ i, |f i| ≤ B) (s : ι → ℝ) :
    |∑ i, s i * f i| ≤ dim ι * ‖s‖ * B := by
  rw [mul_assoc]
  apply sum_abs
  intro i
  rw [abs_mul]
  exact mul_le_mul (coordinate_bound s i) (b i) (abs_nonneg _) (norm_nonneg _)

theorem D2_bound (b : Order2 u B) (s x : ι → ℝ) :
    |D2 s u x| ≤ (dim ι*‖s‖)^2*B := by
  have e (i : ι) : |D1 s (PD i u) x| ≤ dim ι*‖s‖*B :=
    contract_bound (fun j => b i j x) s
  exact (contract_bound e s).trans_eq (by ring)

theorem D3_bound (b : Order3 u B) (s x : ι → ℝ) :
    |D3 s u x| ≤ (dim ι*‖s‖)^3*B :=
  (contract_bound (fun i => D2_bound (b i) s x) s).trans_eq (by ring)

theorem D4_bound (b : Order4 u B) (s x : ι → ℝ) :
    |D4 s u x| ≤ (dim ι*‖s‖)^4*B :=
  (contract_bound (fun i => D3_bound (b i) s x) s).trans_eq (by ring)

theorem third_remainder (c : ContDiff ℝ 3 u) (b : Order3 u B) (hb : 0 ≤ B)
    (x s : ι → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |u (x+t • s) - (u x + D1 s u x*t + D2 s u x*t^2/2)| ≤ (dim ι*‖s‖)^3*B := by
  have hd := dim_nonneg ι
  have a := quadratic_error (ray_one (c.differentiable (by norm_num)) x s)
    (ray_two (c.of_le (by norm_num)) x s) (ray_three c x s)
    (by positivity : 0 ≤ (dim ι*‖s‖)^3*B)
    (fun _ => D3_bound b s _) (show |t-(0:ℝ)| ≤ 1 by simpa using ht)
  simpa only [ray,zero_smul,add_zero,sub_zero,one_pow,mul_one] using a

theorem fourth_remainder (c : ContDiff ℝ 4 u) (b : Order4 u B) (hb : 0 ≤ B)
    (x s : ι → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |u (x+t • s) - (u x + D1 s u x*t + D2 s u x*t^2/2 + D3 s u x*t^3/6)| ≤
      (dim ι*‖s‖)^4*B := by
  have a := cubic_error (ray_one (c.differentiable (by norm_num)) x s)
    (ray_two (c.of_le (by norm_num)) x s) (ray_three (c.of_le (by norm_num)) x s)
    (ray_four c x s) (by positivity : 0 ≤ (dim ι*‖s‖)^4*B)
    (fun _ => D4_bound b s _) (show |t-(0:ℝ)| ≤ 1 by simpa using ht)
  simpa only [ray,zero_smul,add_zero,sub_zero,one_pow,mul_one] using a

theorem centered_first (c : ContDiff ℝ 3 u) (b : Order3 u B) (hb : 0 ≤ B)
    (x s : ι → ℝ) :
    |(u (x+s)-u (x-s))/2-D1 s u x| ≤ (dim ι*‖s‖)^3*B := by
  have l := third_remainder c b hb x s (t := -1) (by norm_num)
  have r := third_remainder c b hb x s (t := 1) (by norm_num)
  rw [neg_smul,one_smul,← sub_eq_add_neg] at l
  rw [one_smul] at r
  rw [abs_le] at l r ⊢
  constructor <;> linarith only [l,r]

theorem centered_second (c : ContDiff ℝ 4 u) (b : Order4 u B) (hb : 0 ≤ B)
    (x s : ι → ℝ) :
    |(u (x+s)+u (x-s)-2*u x)/2-D2 s u x/2| ≤ (dim ι*‖s‖)^4*B := by
  have l := fourth_remainder c b hb x s (t := -1) (by norm_num)
  have r := fourth_remainder c b hb x s (t := 1) (by norm_num)
  rw [neg_smul,one_smul,← sub_eq_add_neg] at l
  rw [one_smul] at r
  rw [abs_le] at l r ⊢
  constructor <;> linarith only [l,r]

#print axioms centered_first
#print axioms centered_second

end NonLocalLib.Application.S12.Interpolation
