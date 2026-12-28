module

public import NonLocalLib.Application.H4FifthStable
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The normalized Caputo weight and its Laplace transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {a β : ℝ}

open Real

def kernel (β r : ℝ) := if 0 < r then r^(-β) / Gamma (1-β) else 0

theorem off (β : ℝ) {r : ℝ} (hr : r ≤ 0) : kernel β r = 0 :=
  ite_eq_right (not_lt_of_ge hr)

theorem kernel_transform (hβ : β < 1) (ha : 0 < a) :
    lap a (kernel β) = a^(β-1) := by
  have hp := sub_pos.mpr hβ
  calc
    _ = (∫ r : ℝ in Ioi 0, r^((1-β)-1) * exp (-(a*r))) / Gamma (1-β) := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro r hr
      rw [weighted,kernel,ite_eq_left (show 0 < r from hr),smul_eq_mul,neg_mul,
        show (1-β)-1 = -β by ring]
      ring
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp ha,
        mul_div_cancel_right₀ _ (Gamma_pos_of_pos hp).ne',one_div,Real.inv_rpow ha.le,
        ← Real.rpow_neg ha.le,neg_sub]

theorem kernel_good (hβ : β < 1) : Good (kernel β) := by
  intro a ha
  apply Integrable.of_integral_ne_zero
  exact (kernel_transform hβ ha).trans_ne (Real.rpow_pos_of_pos ha _).ne'

#print axioms kernel_good

end NonLocalLib.Application.H4.Fifth
