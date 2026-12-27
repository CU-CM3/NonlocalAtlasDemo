module

public import NonLocalLib.Application.I6GradedSelector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementwise estimates above and below the spectral cutoff
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}


variable {A : ℝ}

def spectralFactor (s γ A : ℝ) := (1 + A) * verticalFactor s γ

theorem test_low (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) (hA : 0 ≤ A) (hl : m ≤ (M:ℝ)^2) :
    fullCost s m Y γ A M (test s m Y γ M) ≤
      spectralFactor s γ A * (Y^(2*s)/(M:ℝ)^2) + A * (m^(1-s)/(M:ℝ)^2) := by
  let V := verticalFactor s γ * (Y^(2*s)/(M:ℝ)^2)
  have hp : 0 ≤ V := mul_nonneg (verticalFactor_pos hs (zero_lt_one.trans
    (grade_lower hs hg))).le (by positivity)
  have hpM : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hz : A / (M:ℝ)^2 * (m * V) ≤ A * V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hp) hA).trans_eq (by ring)
  have h₁ : A / (M:ℝ)^2 * (m * (1/m^s)) = A * (m^(1-s)/(M:ℝ)^2) := by
    rw [Real.rpow_sub hm,Real.rpow_one]
    ring
  rw [test,ite_eq_left hl,fullCost]
  apply (add_le_add (trial_error hs hm hY hg hM)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (trial_norm hs hm hY hg hM) hm.le) (div_nonneg hA (sq_nonneg _)))).trans
  change V + A / (M:ℝ)^2 * (m * (1/m^s + V)) ≤ _
  rw [mul_add m,mul_add,h₁,add_comm (A*_),← add_assoc]
  apply (add_le_add_left (add_le_add_right hz V) _).trans_eq
  unfold spectralFactor V
  ring

theorem high_power (hm : 0 < m) (hM : 0 < M) (hl : (M:ℝ)^2 < m) (s : ℝ) :
    1/m^s ≤ m^(1-s)/(M:ℝ)^2 := by
  have hpM : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [Real.rpow_sub hm,Real.rpow_one]
  field_simp
  exact hl.le

end NonLocalLib.Application.I6.Graded
