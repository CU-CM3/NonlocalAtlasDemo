module

public import NonLocalLib.Application.C9RotationInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong estimates as inequalities for dual pairings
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

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem conj_ex (hr : 1 < r) : r.HolderConjugate (r/(r-1)) := by
  rw [Real.holderConjugate_iff]
  have hr' : 0 < r := by linarith
  exact ⟨hr,by rw [inv_div];field_simp;ring⟩

theorem exp_gt (h : r.HolderConjugate a) : 1 < r := (Real.holderConjugate_iff.mp h).1

theorem exp_pos (h : r.HolderConjugate a) : 0 < r := one_pos.trans (exp_gt h)

theorem pair_bound (h : r.HolderConjugate a) (hf : InP r f) (hu : InP a u) :
    |∫ x, f x*u x| ≤ size r f * size a u := by
  rw [size_moment (exp_pos h) hf,size_moment (exp_pos h.symm) hu]
  refine (abs_integral_le_integral_abs).trans ?_
  simpa only [moment,Real.norm_eq_abs,abs_mul,one_div] using
    (integral_mul_le_Lp_mul_Lq_of_nonneg h (ae_of_all _ fun x => norm_nonneg (f x))
      (ae_of_all _ fun x => norm_nonneg (u x)) hf.norm hu.norm)

def Bounded (T : Field n →L[ℝ] Field n) (r C : ℝ) : Prop :=
  ∀ U : Field n, InP r U → InP r (T U) ∧ size r (T U) ≤ C * size r U

theorem Strong.bounded (hr : 0 < r) (hC : 0 ≤ C) (h : Strong T r C) :
    Bounded T r (C^r⁻¹) := by
  intro U hu
  obtain ⟨h1,h2⟩ := h U hu
  refine ⟨h1,?_⟩
  rw [size_moment hr h1,size_moment hr hu,← Real.mul_rpow hC (moment_nn _ _)]
  exact Real.rpow_le_rpow (moment_nn _ _) h2 (by positivity)

def dualPower (r x : ℝ) := polarity x * |x|^(r-1)

theorem dp_meas (r : ℝ) : Measurable (dualPower r) :=
  polarity_meas.mul (by fun_prop)

theorem dp_norm (hr : 1 < r) (x : ℝ) : ‖dualPower r x‖ = ‖x‖^(r-1) := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [dualPower,polarity,h,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (r-1))]
  · simp [h,dualPower,Real.zero_rpow (sub_pos.mpr hr).ne']
  simp [dualPower,polarity,not_lt.mpr h.le,h,abs_of_nonneg h.le,
    abs_of_pos (Real.rpow_pos_of_pos h (r-1))]

theorem dp_dot (hr : 1 < r) (x : ℝ) : x * dualPower r x = ‖x‖^r := by
  have he : x * polarity x = ‖x‖ := by
    rcases lt_trichotomy x 0 with h|h|h
    · simp [polarity,h,abs_of_neg h]
    · simp [h]
    simp [polarity,h,not_lt.mpr h.le,abs_of_pos h]
  rw [dualPower,← mul_assoc,he,← Real.norm_eq_abs,
    mul_comm,← Real.rpow_add_one' (norm_nonneg _) (by linarith : r-1+1 ≠ 0),sub_add_cancel]

end NonLocalLib.Application.C9.Rotation
