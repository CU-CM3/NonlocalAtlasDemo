module

public import NonLocalLib.Application.N16GainPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Finite sums of one-sided differences

Doubling the phase bounds the imaginary part by a constant plus
the real energy of the same finite sum, uniformly in its length.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}


def factor (a : ℝ) := (2:ℝ)^a

theorem factor_pos (a : ℝ) : 0 < factor a := by unfold factor; positivity

theorem factor_gt (ha : 0 < a) : 1 < factor a := one_lt_rpow (by norm_num) ha

theorem factor_lt (ha : a < 1) : factor a < 2 := by
  simpa [factor] using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) ha)

def wave (a : ℝ) : ℕ → ℝ → ℂ
  | 0, t => delta t
  | n+1, t => delta t + (factor a : ℂ)*wave a n (t/2)

theorem re_succ (a : ℝ) (n : ℕ) (t : ℝ) :
    (wave a (n+1) t).re = (delta t).re + factor a * (wave a n (t/2)).re := by
  simp [wave]

theorem re_nn (a : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ (wave a n t).re := by
  induction n generalizing t with
  | zero => exact delta_nn _
  | succ n ih =>
    rw [re_succ]
    exact add_nonneg (delta_nn _) (mul_nonneg (factor_pos a).le (ih _))

theorem norm_succ (a : ℝ) (n : ℕ) (t : ℝ) :
    ‖wave a (n+1) t‖ ≤ ‖delta t‖ + factor a * ‖wave a n (t/2)‖ := by
  rw [wave]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_pos a).le]

theorem half_norm (t : ℝ) :
    ‖delta (t/2)‖ ≤ ‖delta t‖/2 + (delta (t/2)).re := by
  have h := norm_add_le (delta t) (delta (t/2)^2)
  rw [← delta_double,norm_mul,norm_pow,delta_sq] at h
  norm_num at h
  linarith

def amplify (a : ℝ) := 2/(2 - factor a)

theorem amp_id (ha : a < 1) : 1 + factor a * amplify a / 2 = amplify a := by
  have h := (sub_pos.mpr (factor_lt ha)).ne'
  unfold amplify
  field_simp
  ring

theorem amp_ge (ha : a < 1) : 1 ≤ amplify a := by
  rw [amplify,le_div_iff₀ (sub_pos.mpr (factor_lt ha))]
  linarith only [factor_pos a]

theorem wave_sector (ha : a < 1) (n : ℕ) (t : ℝ) :
    ‖wave a n t‖ ≤ amplify a * (‖delta t‖ + ((wave a n t).re - (delta t).re)) := by
  have hp := factor_pos a
  have hd := amp_ge ha
  induction n generalizing t with
  | zero =>
    rw [wave,sub_self,add_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) hd
  | succ n ih =>
    refine (norm_succ _ _ _).trans ?_
    rw [re_succ]
    have h := (ih (t/2)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (half_norm t) _) (zero_le_one.trans hd))
    linarith only [mul_le_mul_of_nonneg_left h hp.le,
      congrArg (fun x : ℝ => x * ‖delta t‖) (amp_id ha)]

theorem wave_linear (ha : a < 1) (n : ℕ) (t : ℝ) :
    ‖wave a n t‖ ≤ amplify a * (2*π*|t|) := by
  have hp := factor_pos a
  induction n generalizing t with
  | zero =>
    exact (delta_linear t).trans (le_mul_of_one_le_left (by positivity) (amp_ge ha))
  | succ n ih =>
    refine (norm_succ _ _ _).trans ((add_le_add (delta_linear t)
      (mul_le_mul_of_nonneg_left (ih (t/2)) hp.le)).trans ?_)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [congrArg (fun x : ℝ => x * (2*π*|t|)) (amp_id ha)]

end NonLocalLib.Application.N16.Gain
