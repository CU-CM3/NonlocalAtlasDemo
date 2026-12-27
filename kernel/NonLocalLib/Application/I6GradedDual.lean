module

public import NonLocalLib.Application.I6GradedPrimal
public import NonLocalLib.Application.I6GradedDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform dual-load bounds for all frequencies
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

theorem dual_mode (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m)
    (hY : 1 ≤ Y) (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) (hA : 0 ≤ A) :
    fullCost s m Y γ A M (test s m Y γ M) ≤
      dualFactor s γ A * (Y^(2*s)/((M:ℝ)^2)^s) := by
  have hy := zero_lt_one.trans_le hY
  have hc := spectralFactor_pos hs hg hA
  have hpM : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have h₁ : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have h₂ : 1/((M:ℝ)^2)^s ≤ Y^(2*s)/((M:ℝ)^2)^s :=
    div_le_div_of_nonneg_right (Real.one_le_rpow hY (by linarith [hs.1])) (by positivity)
  rw [dualFactor,add_mul]
  rcases le_or_gt m ((M:ℝ)^2) with hl|hh
  · have h : m^(1-s)/(M:ℝ)^2 ≤ 1/((M:ℝ)^2)^s := by
      apply (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hm.le hl (sub_nonneg.mpr hs.2.le)) (sq_nonneg (M:ℝ))).trans_eq
      rw [Real.rpow_sub (sq_pos_of_pos hpM),Real.rpow_one]
      field_simp
    apply (test_low hs hm hy hg hM hA hl).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (Real.rpow_le_self_of_one_le
        (one_le_pow₀ h₁) hs.2.le)) hc.le)
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (h.trans h₂) (by positivity) (by positivity))
  apply (test_high hs hm hy hh γ A).trans
  apply le_add_of_nonneg_of_le (by positivity)
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (Real.rpow_le_rpow (sq_nonneg _) hh.le hs.1.le)).trans
    (h₂.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hA)))

#print axioms primal_mode
#print axioms dual_mode

end NonLocalLib.Application.I6.Graded
