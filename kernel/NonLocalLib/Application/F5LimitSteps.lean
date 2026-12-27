module

public import NonLocalLib.Application.F5LimitSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A vertical sign difference integrates to the height difference
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical


def stepAt (a t : ℝ) : ℝ := if t < a then 1 else -1

theorem single_ae (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  rw [ae_iff]
  simp

theorem step_pos {a b : ℝ} (hle : b ≤ a) :
    (∫ l : ℝ, stepAt a l - stepAt b l) = 2*(a-b) := by
  have eq : (fun l => stepAt a l - stepAt b l) = (Ico b a).indicator (fun _ => (2:ℝ)) := by
    ext l
    by_cases h : l < b
    · have hl : l < a := h.trans_le hle
      simp [stepAt,h,hl,h.not_ge]
    have hp := not_lt.mp h
    by_cases e : l < a
    · simp [stepAt,e,h,hp]
      ring
    simp [stepAt,h,e]
  rw [eq,integral_indicator_const _ measurableSet_Ico,Measure.real,Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle),smul_eq_mul,mul_comm]

theorem integral_step (a b : ℝ) :
    (∫ l : ℝ, stepAt a l - stepAt b l) = 2*(a-b) := by
  rcases le_total b a with h|h
  · exact step_pos h
  have eq : (fun l => stepAt a l - stepAt b l) =
      fun l => -(stepAt b l - stepAt a l) := by ext; ring
  rw [eq,integral_neg,step_pos h]
  ring

theorem step_reflect {a l : ℝ} (h : l ≠ -a) : stepAt a (-l) = -stepAt (-a) l := by
  rcases lt_or_gt_of_ne h with m|m
  · simp [stepAt,m,show ¬(-l<a) by linarith]
  simp [stepAt,m.not_gt,show -l<a by linarith]

end NonLocalLib.Application.F5.Passage
