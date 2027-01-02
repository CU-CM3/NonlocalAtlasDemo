module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimSampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Tail estimates and the probability requested by (66)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

open Real

theorem expo {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n:ℝ)*exp (-a*n)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,Real.rpow_one] using ht

theorem loss_zero {h : ℝ} (hh : 0 < h) : Tendsto (fun n => loss n h) atTop (𝓝 0) := by
  have hp : 0 < scale h := by unfold scale radius; positivity
  have ht := (expo (sq_pos_of_pos hp)).const_mul (4*exp 2)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  rw [loss,sub_eq_add_neg,exp_add,neg_mul,mul_comm ((scale h)^2)]
  ring

def requested (c C h : ℝ) (n : ℕ) :=
  1 - C*exp (-c*h^2*n*h^4 + log n)

theorem requested_one {c : ℝ} (C : ℝ) {h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    Tendsto (requested c C h) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((expo (by positivity : 0 < c*h^6)).const_mul C)
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [requested,exp_add,exp_log (by positivity : 0 < (n:ℝ)),
    show -c*h^2*(n:ℝ)*h^4 = -(c*h^6)*n by ring]
  ring

end NonLocalLib.Application.G8.Rim
