module

public import NonLocalLib.Application.S12InterpolationFactor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · A local dual for the center spline

The signed cubic on one cell extracts the center coefficient.
Its four pairings and squared norm are exact rational integrals.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def dualPoly (t : ℝ) := -64 + 780*t - 1920*t^2 + 1260*t^3

theorem dual_cont : Continuous dualPoly := by unfold dualPoly; fun_prop

theorem moments6 (a b c d e f g : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, a + 2*b*t + 3*c*t^2 + 4*d*t^3 + 5*e*t^4 + 6*f*t^5 + 7*g*t^6) =
      a+b+c+d+e+f+g := by
  let P := fun t : ℝ => a*t + b*t^2 + c*t^3 + d*t^4 + e*t^5 + f*t^6 + g*t^7
  let p := fun t : ℝ => a + 2*b*t + 3*c*t^2 + 4*d*t^3 + 5*e*t^4 + 6*f*t^5 + 7*g*t^6
  have der (t : ℝ) : HasDerivAt P (p t) t := by
    have q := hasDerivAt_id' t
    unfold P p
    convert ((((((q.const_mul a).add ((q.pow 2).const_mul b)).add
      ((q.pow 3).const_mul c)).add ((q.pow 4).const_mul d)).add
      ((q.pow 5).const_mul e)).add ((q.pow 6).const_mul f)).add
      ((q.pow 7).const_mul g) using 1
    norm_num
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => der t) ((show Continuous p by unfold p; fun_prop).intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  simpa [p,P] using h

theorem dual_slot0 :
    (∫ t in Ioc (0:ℝ) 1, dualPoly t * ((1-t)^3/6)) = 0 := by
  apply Eq.trans _ ((moments6 (-32/3) (81) (-742/3) (1178/3) (-344) (475/3) (-30)).trans (by norm_num))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  unfold dualPoly
  ring

theorem dual_slot1 :
    (∫ t in Ioc (0:ℝ) 1, dualPoly t * ((4-6*t^2+3*t^3)/6)) = 1 := by
  apply Eq.trans _ ((moments6 (-128/3) (260) (-1216/3) (7) (462) (-370) (90)).trans (by norm_num))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  unfold dualPoly
  ring

theorem dual_slot2 :
    (∫ t in Ioc (0:ℝ) 1, dualPoly t * ((4-6*(1-t)^2+3*(1-t)^3)/6)) = 0 := by
  apply Eq.trans _ ((moments6 (-32/3) (49) (38/3) (-82) (-144) (265) (-90)).trans (by norm_num))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  unfold dualPoly
  ring

theorem dual_slot3 :
    (∫ t in Ioc (0:ℝ) 1, dualPoly t * (t^3/6)) = 0 := by
  apply Eq.trans _ ((moments6 (0) (0) (0) (-8/3) (26) (-160/3) (30)).trans (by norm_num))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  unfold dualPoly
  ring

theorem dual_slot4 :
    (∫ t in Ioc (0:ℝ) 1, dualPoly t * (dualPoly t)) = 576 := by
  apply Eq.trans _ ((moments6 (4096) (-49920) (284720) (-789120) (1130400) (-806400) (226800)).trans (by norm_num))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  unfold dualPoly
  ring

end NonLocalLib.Application.S12.Interpolation
