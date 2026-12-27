module

public import NonLocalLib.Application.I6GradedSum
public import NonLocalLib.Application.I6GradedTraceGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A spectral choice of admissible nodal values for the tensor estimate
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


def test (s m Y γ : ℝ) (M : ℕ) : ℕ → ℝ :=
  if m ≤ (M:ℝ)^2 then trial s m Y γ M else 0

def fullCost (s m Y γ A : ℝ) (M : ℕ) (w : ℕ → ℝ) :=
  defect s m Y γ M w + A / (M:ℝ)^2 * (m * (energySum s m Y γ M w / constant s))

theorem test_top (hM : 0 < M) (s m Y γ : ℝ) : test s m Y γ M M = 0 := by
  unfold test
  split
  · exact trial_top hM _ _ _ _
  rfl

theorem work_zero (s m a b : ℝ) : work s m a b 0 0 = 0 := by
  simp [work,cost,segment]

theorem energy_zero (s m Y γ : ℝ) (M : ℕ) : energySum s m Y γ M 0 = 0 := by
  simp [energySum,layerWork,work_zero]

theorem energy_nonneg (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) (w : ℕ → ℝ) :
    0 ≤ energySum s m Y γ M w := by
  have hγ := zero_lt_one.trans (grade_lower hs hg)
  apply Finset.sum_nonneg
  intro k hk
  exact work_nonneg hm.le
    (level_range hY hγ hM (Finset.mem_range.mp hk).le).1
    (level_strict hY hγ hM (Nat.lt_succ_self _)).le _ _ _

theorem bottom_upper (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y) :
    value s m Y 0 ≤ 1/m^s :=
  sub_nonneg.mp (trace_difference hs hm hY.le).1

theorem test_high (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hh : (M:ℝ)^2 < m) (γ A : ℝ) :
    fullCost s m Y γ A M (test s m Y γ M) ≤ 1/m^s := by
  simpa only [fullCost,test,ite_eq_right hh.not_ge,defect,energy_zero,Pi.zero_apply,mul_zero,
    sub_zero,zero_div,add_zero] using bottom_upper hs hm hY

theorem trial_norm (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) :
    energySum s m Y γ M (trial s m Y γ M) / constant s ≤
      1/m^s + verticalFactor s γ * (Y^(2*s)/(M:ℝ)^2) := by
  have h₁ : trial s m Y γ M 0 ≤ value s m Y 0 :=
    (value_anti hs hm hY.le) (left_mem_Icc.mpr hY.le)
      (level_range hY (zero_lt_one.trans (grade_lower hs hg)) hM (show 1 ≤ M from hM))
      (level_pos hY (zero_lt_one.trans (grade_lower hs hg)) hM Nat.one_pos).le
  have h := trial_error hs hm hY hg hM
  unfold defect at h
  linarith only [h,h₁,bottom_upper hs hm hY]

end NonLocalLib.Application.I6.Graded
