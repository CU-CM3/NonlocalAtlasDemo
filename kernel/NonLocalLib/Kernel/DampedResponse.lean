module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two exponential time scales

Exact convolution of the two exponentials. Equal rates are
allowed throughout. A uniform bound without a time factor follows
when the rates are separated by a fixed positive distance.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DampedResponse

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real

variable {a b c d t : ℝ} {f w : ℝ → ℝ}

def weight (a b t : ℝ) :=
  exp (-a*t) * ∫ s in (0:ℝ)..t, exp ((a-b)*s)

theorem resonant (a t : ℝ) : weight a a t = t*exp (-a*t) := by
  simp [weight,mul_comm]

theorem separated (hab : b < a) (t : ℝ) :
    weight a b t = (exp (-b*t)-exp (-a*t))/(a-b) := by
  have hn := (sub_pos.mpr hab).ne'
  have he : (∫ s in (0:ℝ)..t, exp ((a-b)*s)) = (exp ((a-b)*t)-1)/(a-b) := by
    have hi : Continuous (fun s : ℝ => exp ((a-b)*s)) := by fun_prop
    have hd (x : ℝ) : HasDerivAt (fun s => exp ((a-b)*s)/(a-b)) (exp ((a-b)*x)) x := by
      convert (((hasDerivAt_id' x).const_mul (a-b)).exp.div_const (a-b)) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd s) (hi.intervalIntegrable 0 t),mul_zero,exp_zero,sub_div]
  unfold weight
  rw [he,← mul_div_assoc,mul_sub,← exp_add,show -a*t+(a-b)*t = -b*t by ring,mul_one]

theorem weak_bound (hab : b ≤ a) (ht : 0 ≤ t) :
    weight a b t ≤ t*exp (-b*t) := by
  have hg : Continuous (fun s : ℝ => exp ((a-b)*s)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) ht
    (hg.intervalIntegrable 0 t) (continuous_const (y := exp ((a-b)*t)) |>.intervalIntegrable 0 t)
    (fun s hs => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hab)))
  unfold weight
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_left_comm,← exp_add,
    show -a*t+(a-b)*t = -b*t by ring]

theorem strong_bound (hd : 0 < d) (hab : b+d ≤ a) (t : ℝ) :
    weight a b t ≤ exp (-b*t)/d := by
  rw [separated (by linarith : b < a)]
  exact (div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le)
    (by linarith : 0 ≤ a-b)).trans
    (div_le_div_of_nonneg_left (exp_pos _).le hd (by linarith))

#print axioms resonant
#print axioms separated
#print axioms strong_bound

end NonLocalLib.Kernel.DampedResponse
