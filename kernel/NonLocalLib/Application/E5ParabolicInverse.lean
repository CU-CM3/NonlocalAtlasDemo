module

public import NonLocalLib.Application.E5ParabolicGeometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder transfer at the zero endpoint without a positive lower bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {a b e j s t h k d c p m w l u v A B C D L M K H α β δ κ θ ε q r R : ℝ}
variable {ξ ρ : ℝ}

def inverseRate (p C A : ℝ) := if p ≤ 1 then C^p else 2*p*A^(p-1)*C

theorem inverseRate_pos (hp : 0 < p) (hC : 0 < C) (hA : 0 < A) :
    0 < inverseRate p C A := by
  unfold inverseRate
  split <;> positivity

theorem exponent_mem (hp : 0 < p) (ha : α ∈ Ioo (0:ℝ) 1) :
    α*min p 1 ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos ha.1 (lt_min hp one_pos),(mul_le_of_le_one_right ha.1.le
    (min_le_right p 1)).trans_lt ha.2⟩

theorem inverse_one (hp : 0 < p) (hC : 0 < C) (hA : 0 < A)
    (hu : 0 ≤ u) (hv : v ≤ A) (huv : u ≤ v) (hd : 0 ≤ d)
    (he : v-u ≤ C*d^α) :
    v^p-u^p ≤ inverseRate p C A * d^(α*min p 1) := by
  unfold inverseRate
  split
  next hp' =>
    rw [min_eq_left hp',Real.rpow_mul hd,← Real.mul_rpow hC.le (Real.rpow_nonneg hd _)]
    have h := shift_down hp hp' hu (le_refl 0) (sub_nonneg.mpr huv)
    rw [add_sub_cancel,add_zero,Real.zero_rpow hp.ne',sub_zero] at h
    exact h.trans (Real.rpow_le_rpow (sub_nonneg.mpr huv) he hp.le)
  next hp' =>
    rw [min_eq_right (le_of_not_ge hp'),mul_one,mul_assoc _ C]
    exact (slope_top hp hA hu huv hv (.inl (le_of_not_ge hp'))).trans
      (mul_le_mul_of_nonneg_left he (by positivity))

theorem inverse_bound (hp : 0 < p) (hC : 0 < C) (hA : 0 < A)
    (hu : u ∈ Icc (0:ℝ) A) (hv : v ∈ Icc (0:ℝ) A) (hd : 0 ≤ d)
    (he : dist u v ≤ C*d^α) :
    dist (u^p) (v^p) ≤ inverseRate p C A * d^(α*min p 1) := by
  rw [Real.dist_eq] at he ⊢
  rcases le_total v u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv.1 h hp.le))]
    exact inverse_one hp hC hA hv.1 hu.2 h hd ((le_abs_self _).trans he)
  rw [abs_sub_comm] at he ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu.1 h hp.le))]
  exact inverse_one hp hC hA hu.1 hv.2 h hd ((le_abs_self _).trans he)

end NonLocalLib.Application.E5Parabolic
