module

public import NonLocalLib.Application.N16GainDyadic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Uniform directional multiplier estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}


def gap (a : ℝ) := 2/(factor a - 1)
def cost (a : ℝ) := 4*π*amplify a + gap a

theorem gap_pos (ha : 0 < a) : 0 < gap a := div_pos (by norm_num) (sub_pos.mpr (factor_gt ha))

theorem cost_pos (ha : 0 < a) (hl : a < 1) : 0 < cost a := by
  have h := amp_ge hl
  exact add_pos (by positivity) (gap_pos ha)

theorem absorb (ha : 0 < a) : 2 + gap a = factor a * gap a := by
  have h := (sub_pos.mpr (factor_gt ha)).ne'
  unfold gap
  field_simp
  ring

theorem wave_power (ha : 0 < a) (hl : a < 1) (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖wave a n t‖ + gap a ≤ cost a * |t|^a := by
  have hp := factor_pos a
  have hc := cost_pos ha hl
  have h₀ := amp_ge hl
  induction n generalizing t with
  | zero =>
    refine le_trans ?_ (le_mul_of_one_le_right hc.le (one_le_rpow ht ha.le))
    rw [wave,cost]
    exact add_le_add (le_trans (delta_two t) (by nlinarith [pi_gt_three])) le_rfl
  | succ n ih =>
    rcases le_total |t| 2 with ht'|ht'
    · refine le_trans ?_ (le_mul_of_one_le_right hc.le (one_le_rpow ht ha.le))
      rw [cost]
      refine add_le_add ((wave_linear hl _ _).trans ?_) le_rfl
      nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ π*amplify a by positivity)]
    have hi := ih (t := t/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
    calc
      _ ≤ 2 + factor a * ‖wave a n (t/2)‖ + gap a :=
        add_le_add ((norm_succ a n t).trans (add_le_add (delta_two _) le_rfl)) le_rfl
      _ = factor a * (‖wave a n (t/2)‖ + gap a) := by linarith only [absorb ha]
      _ ≤ factor a * (cost a * |t/2|^a) := mul_le_mul_of_nonneg_left hi hp.le
      _ = _ := by
        rw [mul_left_comm, factor, ← mul_rpow (by norm_num) (abs_nonneg _),
          abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ (by norm_num)]

theorem upper (ha : 0 < a) (hl : a < 1) (n : ℕ) (t : ℝ) :
    ‖wave a n t‖ ≤ cost a * (max 1 |t|)^a := by
  rcases le_total 1 |t| with ht|ht
  · rw [max_eq_right ht]
    exact (le_add_of_nonneg_right (gap_pos ha).le).trans (wave_power ha hl n ht)
  rw [max_eq_left ht,one_rpow,cost]
  have h := amp_ge hl
  refine (wave_linear hl n t).trans ?_
  nlinarith only [gap_pos ha,mul_le_mul_of_nonneg_left ht
    (show 0 ≤ π*amplify a by positivity),show 0 < π*amplify a by positivity]

end NonLocalLib.Application.N16.Gain
