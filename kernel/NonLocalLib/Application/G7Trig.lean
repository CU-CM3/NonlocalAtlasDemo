module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Sequence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · A smooth test with the same sign comparison at every bandwidth
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def trig (x : ℝ) := sin (2*π*x) + 1 - cos (2*π*x)

def trigCircle (x : UnitAddCircle) :=
  (AddCircle.toCircle x : ℂ).im + 1 - (AddCircle.toCircle x : ℂ).re

theorem trig_lift (x : ℝ) : trigCircle x = trig x := by
  simp only [trigCircle,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [trig,Complex.add_im,Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,
    Complex.mul_I_im,Complex.mul_I_re,neg_zero,zero_add,add_zero]

theorem trig_periodic : Function.Periodic trig 1 := by
  intro x
  rw [trig,trig,mul_add,mul_one,sin_periodic,cos_periodic]

theorem trig_cts : Continuous trigCircle := by unfold trigCircle; fun_prop

theorem trig_smooth : ContDiff ℝ 3 trig := by unfold trig; fun_prop

theorem trig_zero : trigCircle 0 = 0 := by simp [trigCircle]

theorem pair_sign (x : UnitAddCircle) : 0 ≤ trigCircle x + trigCircle (-x) := by
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico x
  rw [← AddCircle.coe_neg,trig_lift,trig_lift,trig,trig,mul_neg,sin_neg,cos_neg]
  linarith [cos_le_one (2*π*t)]

def velocity (x : ℝ) := (2*π) * (cos (2*π*x)+sin (2*π*x))

theorem velocity_value (x : ℝ) : deriv trig x = velocity x := by
  have h := (hasDerivAt_id' x).const_mul (2*π)
  have he := ((h.sin.add_const 1).sub h.cos).deriv
  simp only [Pi.sub_def] at he
  unfold trig velocity
  rw [he]
  ring

def divergence4 := deriv (fun x => |deriv trig x|^2*deriv trig x) 0

theorem divergence_value : divergence4 = 3*(2*π)^4 := by
  have h := (hasDerivAt_id' (0:ℝ)).const_mul (2*π)
  have he := (((h.cos.add h.sin).const_mul (2*π)).pow 3).deriv
  unfold divergence4
  simp_rw [velocity_value,sq_abs,← pow_succ]
  simp only [Pi.pow_def,Pi.add_def] at he
  unfold velocity
  rw [he]
  norm_num
  ring

end NonLocalLib.Application.G7.Endpoint
