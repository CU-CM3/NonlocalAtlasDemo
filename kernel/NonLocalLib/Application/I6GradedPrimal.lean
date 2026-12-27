module

public import NonLocalLib.Application.I6GradedFrequencies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted mode bounds for the primal approximation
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


variable {A c : ℝ}

def primalFactor (s γ A c : ℝ) := spectralFactor s γ A / (c^2)^(1-s) + (1 + A)

def dualFactor (s γ A : ℝ) := spectralFactor s γ A + (1 + A)

theorem spectralFactor_pos (hs : s ∈ Ioo (0:ℝ) 1) (hg : 3 ≤ γ*(2*s)) (hA : 0 ≤ A) :
    0 < spectralFactor s γ A :=
  mul_pos (by linarith) (verticalFactor_pos hs (zero_lt_one.trans (grade_lower hs hg)))

theorem primalFactor_pos (hs : s ∈ Ioo (0:ℝ) 1) (hg : 3 ≤ γ*(2*s)) (hA : 0 ≤ A)
    (hc : 0 < c) : 0 < primalFactor s γ A c :=
  add_pos (div_pos (spectralFactor_pos hs hg hA) (Real.rpow_pos_of_pos (sq_pos_of_pos hc) _))
    (by linarith)

theorem dualFactor_pos (hs : s ∈ Ioo (0:ℝ) 1) (hg : 3 ≤ γ*(2*s)) (hA : 0 ≤ A) :
    0 < dualFactor s γ A :=
  add_pos (spectralFactor_pos hs hg hA) (by linarith)

theorem primal_mode (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hm : c^2 ≤ m)
    (hY : 1 ≤ Y) (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) (hA : 0 ≤ A) :
    fullCost s m Y γ A M (test s m Y γ M) ≤
      primalFactor s γ A c * (Y^(2*s)/(M:ℝ)^2) * m^(1-s) := by
  have hy := zero_lt_one.trans_le hY
  have hp := (sq_pos_of_pos hc).trans_le hm
  have hc' := spectralFactor_pos hs hg hA
  have h₁ : spectralFactor s γ A * (Y^(2*s)/(M:ℝ)^2) ≤
      spectralFactor s γ A / (c^2)^(1-s) * (Y^(2*s)/(M:ℝ)^2) * m^(1-s) := by
    have h := Real.rpow_le_rpow (sq_nonneg _) hm (sub_nonneg.mpr hs.2.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [div_mul_eq_mul_div,mul_comm _ ((c^2)^(1-s)),mul_div_cancel₀ _ (by positivity)]
  have h₂ : m^(1-s)/(M:ℝ)^2 ≤ Y^(2*s)/(M:ℝ)^2 * m^(1-s) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow hY (by linarith [hs.1]))) (sq_nonneg _)
  rw [primalFactor,add_mul,add_mul]
  rcases le_or_gt m ((M:ℝ)^2) with hl|hh
  · apply (test_low hs hp hy hg hM hA hl).trans
    exact add_le_add h₁ (mul_le_mul (le_add_of_nonneg_left zero_le_one) h₂
      (by positivity) (by positivity) |>.trans_eq (by ring))
  apply ((test_high hs hp hy hh γ A).trans (high_power hp hM hh s)).trans
  apply le_add_of_nonneg_of_le (by positivity)
  exact h₂.trans ((le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hA)).trans_eq
    (by ring))

end NonLocalLib.Application.I6.Graded
