module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Signed part of the quadratic quadrature rule

Huang–Oberman, arXiv:1311.7691v3, §3.1 and §3.3, pp. 9–11.
The odd-node polynomial changes sign at distance one. The first interior
odd index (three) requires a sharper bound than the rest of the grid.
Here the negative part is integrated explicitly, including the near pole.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set MeasureTheory

/-- Odd basis in the scaled nonnegative distance from the node, up to two. -/
def oddBasis (t : ℝ) : ℝ := (1 - t) * (2 - t) / 2

theorem odd_left {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ oddBasis t :=
  div_nonneg (mul_nonneg (by linarith [ht.2]) (by linarith [ht.2])) (by norm_num)

theorem odd_right {t : ℝ} (ht : t ∈ Icc 1 2) : oddBasis t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (by linarith [ht.2])) (by norm_num)

theorem odd_cont : Continuous oddBasis := by
  unfold oddBasis
  fun_prop

theorem odd_int (a b : ℝ) :
    (∫ t in a..b, oddBasis t) =
      (b - 3*b^2/4 + b^3/6) - (a - 3*a^2/4 + a^3/6) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x - 3*x^2/4 + x^3/6) _ (odd_cont.intervalIntegrable _ _)
  intro x _
  have dx := hasDerivAt_id' x
  convert (dx.sub (((dx.pow 2).const_mul 3).div_const 4)).add ((dx.pow 3).div_const 6) using 1
  unfold oddBasis
  ring

theorem odd_front : (∫ t in (0:ℝ)..1, oddBasis t) = 5/12 := by
  rw [odd_int]; norm_num

theorem odd_back : (∫ t in (1:ℝ)..2, oddBasis t) = -(1/12) := by
  rw [odd_int]; norm_num

def pole (t : ℝ) := oddBasis t / (3-t)^3

theorem pole_int : IntervalIntegrable pole volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact odd_cont.continuousOn.div (by fun_prop)
    (fun x hx => pow_ne_zero _ (by linarith [hx.2]))

theorem pole_value : (∫ t in (1:ℝ)..2, pole t) = (log 2 - 3/4)/2 := by
  let F := fun x : ℝ => -(log (3-x) + 3/(3-x) - 1/(3-x)^2)/2
  have deriv (x : ℝ) (hx : x ∈ uIcc (1:ℝ) 2) : HasDerivAt F (pole x) x := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    have dn : 3-x ≠ 0 := by linarith [hx.2]
    have d := (hasDerivAt_id' x).const_sub (3:ℝ)
    have h₃ := (hasDerivAt_const x (3:ℝ)).fun_div d dn
    have h₁ := (hasDerivAt_const x (1:ℝ)).fun_div (d.pow 2) (pow_ne_zero 2 dn)
    convert ((((d.log dn).add h₃).sub h₁).neg).div_const 2 using 1
    unfold pole oddBasis
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv pole_int]
  dsimp [F]
  norm_num
  ring

/-- Quantitative comparison for the largest possible negative contribution. -/
theorem third_margin :
    0 < 2 * (∫ t in (0:ℝ)..1, oddBasis t) +
      (27 * (∫ t in (1:ℝ)..2, pole t) + 3/4 * (∫ t in (1:ℝ)..2, oddBasis t)) := by
  rw [odd_front, pole_value, odd_back]
  linarith [log_two_gt_d9]

end NonLocalLib.Application.N14.Quadrature
