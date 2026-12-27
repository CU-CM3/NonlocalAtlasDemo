module

public import NonLocalLib.Application.I6GradedEnergy
public import NonLocalLib.Application.I6GradedWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining interpolation and grading without eigenvalue-dependent constants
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


def gradeFactor (s γ : ℝ) := cellFactor s (ratio γ) * meshFactor γ ^ 3

theorem gradeFactor_pos (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < γ) : 0 < gradeFactor s γ := by
  have := ratio_pos γ
  have := vertical_pos hs
  have := meshFactor_pos hg
  unfold gradeFactor cellFactor
  positivity

theorem graded_cost (hs : s ∈ Ioo (0:ℝ) 1) (hY : 0 < Y) (hg : 3 ≤ γ*(2*s))
    (hM : 0 < M) (hk : 0 < k) :
    cellFactor s (ratio γ) * (level Y γ M (k+1) - level Y γ M k)^3 *
        level Y γ M k ^ (2*s-3) ≤
      (gradeFactor s γ * Y^(2*s)) * ((k:ℝ)+1)^(γ*(2*s)-3) / (M:ℝ)^(γ*(2*s)) := by
  have h₁ := grade_lower hs hg
  have hγ := zero_lt_one.trans h₁
  have h₀ := level_pos hY hγ hM hk
  have h₃ : level Y γ M k ^ 3 * level Y γ M k ^ (2*s-3) = level Y γ M k ^ (2*s) := by
    rw [← Real.rpow_natCast,← Real.rpow_add h₀,show ((3:ℕ):ℝ)+(2*s-3)=2*s by push_cast; ring]
  have hd : 0 ≤ level Y γ M (k+1) - level Y γ M k :=
    sub_nonneg.mpr (level_strict hY hγ hM (Nat.lt_succ_self _)).le
  have hf : 0 ≤ cellFactor s (ratio γ) :=
    mul_nonneg (mul_nonneg (by norm_num) (ratio_pos _).le) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (layer_width hY h₁.le M hk) 3) hf)
    (Real.rpow_nonneg h₀.le _)).trans
  calc
    _ = gradeFactor s γ * (level Y γ M k ^ (2*s) / (k:ℝ)^3) := by
      rw [← h₃]
      unfold gradeFactor
      ring
    _ = (gradeFactor s γ * Y^(2*s)) * (k:ℝ)^(γ*(2*s)-3) / (M:ℝ)^(γ*(2*s)) := by
      rw [level_power_div hY M hk]
      ring
    _ ≤ _ := by
      have hc := gradeFactor_pos hs hγ
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
          (sub_nonneg.mpr hg)) (by positivity)) (by positivity)

end NonLocalLib.Application.I6.Graded
