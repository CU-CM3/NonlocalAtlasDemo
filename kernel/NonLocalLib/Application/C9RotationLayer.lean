module

public import NonLocalLib.Application.C9RotationNorm
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar integrals for splitting at an amplitude threshold
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

local notation "dt" => (volume.restrict (Ioi (0:ℝ)))
variable {m : ℝ}


def layer (r a x t : ℝ) :=
  if (if a < r then t ≤ x else x < t) then t^(r-a-1)*x^a else 0

theorem layer_pos (r a : ℝ) {x : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ layer r a x t := by
  unfold layer
  split <;> positivity

theorem layer_value (hr : 0 < r) (_ha : 0 ≤ a) (he : a ≠ r) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioi (0:ℝ), layer r a x t) = x^r / |r-a| := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [Real.zero_rpow hr.ne',zero_div]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    by_cases h : a < r
    · simp [layer,h,not_le.mpr ht]
    simp [layer,h,Real.zero_rpow (show a ≠ 0 by linarith)]
  have e := Real.rpow_add h (r-a) a
  rw [sub_add_cancel] at e
  rcases lt_or_gt_of_ne he with h'|h'
  · have hl : layer r a x = (Iic x).indicator (fun t => t^(r-a-1)*x^a) := by
      funext t
      simp only [layer,ite_eq_left h',indicator,mem_Iic]
    rw [hl,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,integral_mul_const,
      ← intervalIntegral.integral_of_le hx,integral_rpow (Or.inl (by linarith)),sub_add_cancel,
      Real.zero_rpow (sub_pos.mpr h').ne',sub_zero,abs_of_pos (sub_pos.mpr h'),e]
    ring
  have hl : layer r a x = (Ioi x).indicator (fun t => t^(r-a-1)*x^a) := by
    funext t
    simp only [layer,ite_eq_right (not_lt.mpr h'.le),indicator,mem_Ioi]
  rw [hl,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hx),
    integral_mul_const,integral_Ioi_rpow_of_lt (by linarith) h,sub_add_cancel,e,
    abs_of_neg (sub_neg.mpr h'),div_neg]
  ring

theorem layer_int (hr : 0 < r) (ha : 0 ≤ a) (he : a ≠ r) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (layer r a x) dt := by
  rcases hx.eq_or_lt with h|h
  · subst x
    apply (integrable_zero _ _ _).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    by_cases h : a < r
    · simp [layer,h,not_le.mpr ht]
    simp [layer,h,Real.zero_rpow (show a ≠ 0 by linarith)]
  by_contra hn
  have hv := layer_value hr ha he hx
  rw [integral_undef hn] at hv
  exact (div_pos (Real.rpow_pos_of_pos h _) (abs_pos.mpr (sub_ne_zero.mpr he.symm))).ne hv

end NonLocalLib.Application.C9.Rotation
