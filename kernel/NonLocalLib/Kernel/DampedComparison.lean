module

public import NonLocalLib.Kernel.DampedResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing estimate with no endpoint differentiability

Apply the scalar integrating factor on a compact interval.
The load may change sign. Its upper bound carries an explicit
rate, which may coincide with the damping rate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DampedResponse

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real

variable {a b c d t : ℝ} {f w : ℝ → ℝ}

structure Problem (a : ℝ) (f w : ℝ → ℝ) (t : ℝ) : Prop where
  time : 0 ≤ t
  load : ContinuousOn f (Icc 0 t)
  cont : ContinuousOn w (Icc 0 t)
  deriv : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt w (f s-a*w s) s

theorem Problem.formula (h : Problem a f w t) :
    w t = exp (-a*t) * (w 0 + ∫ s in (0:ℝ)..t, exp (a*s)*f s) := by
  have hc : Continuous (fun s : ℝ => exp (a*s)) := by fun_prop
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s => exp (a*s)*w s) (exp (a*s)*f s) s := by
    convert (((hasDerivAt_id' s).const_mul a).exp.mul (h.deriv s hs)) using 1
    ring
  have hi := (hc.continuousOn.mul h.load)
  rw [← uIcc_of_le h.time] at hi
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.time
    (hc.continuousOn.mul h.cont) hd hi.intervalIntegrable
  simp only [Pi.mul_apply] at he
  rw [he,mul_zero,exp_zero,one_mul,add_sub_cancel,← mul_assoc,← exp_add,
    neg_mul,neg_add_cancel,exp_zero,one_mul]

theorem Problem.bound (h : Problem a f w t)
    (hf : ∀ s ∈ Icc (0:ℝ) t, |f s| ≤ c*exp (-b*s)) :
    |w t| ≤ exp (-a*t)*|w 0| + c*weight a b t := by
  let g := fun s => exp (a*s)*f s
  have hi : ContinuousOn g (uIcc 0 t) := by
    rw [uIcc_of_le h.time]
    exact (show Continuous (fun s : ℝ => exp (a*s)) by fun_prop).continuousOn.mul h.load
  have hj : Continuous (fun s : ℝ => c*exp ((a-b)*s)) := by fun_prop
  have he : |∫ s in (0:ℝ)..t, g s| ≤ c*∫ s in (0:ℝ)..t, exp ((a-b)*s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs h.time).trans
      (intervalIntegral.integral_mono_on h.time hi.abs.intervalIntegrable
        (hj.intervalIntegrable _ _) ?_)
    intro s hs
    unfold g
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (hf s hs) (exp_pos _).le).trans_eq
    rw [mul_left_comm,← exp_add,show a*s + -b*s = (a-b)*s by ring]
  rw [h.formula,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add le_rfl he)) (exp_pos _).le).trans_eq
  unfold weight
  ring

theorem Problem.uniform (h : Problem a f w t) (hc : 0 ≤ c) (hab : b ≤ a)
    (hf : ∀ s ∈ Icc (0:ℝ) t, |f s| ≤ c*exp (-b*s)) :
    |w t| ≤ (|w 0|+c*t)*exp (-b*t) ∧
      ∀ d : ℝ, 0 < d → b+d ≤ a → |w t| ≤ (|w 0|+c/d)*exp (-b*t) := by
  have h₁ := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) h.time)) (abs_nonneg (w 0))
  constructor
  · exact (h.bound hf).trans ((add_le_add h₁
      (mul_le_mul_of_nonneg_left (weak_bound hab h.time) hc)).trans_eq (by ring))
  intro d hd ha
  exact (h.bound hf).trans ((add_le_add h₁
    (mul_le_mul_of_nonneg_left (strong_bound hd ha t) hc)).trans_eq (by ring))

#print axioms Problem.uniform

end NonLocalLib.Kernel.DampedResponse
