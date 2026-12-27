module

public import NonLocalLib.Application.I6GradedTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping vertical energy and a uniform bottom-cell error

The normalisation uses the exact trace on the finite cylinder. No condition linking the height to a logarithm is needed for this part.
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


theorem trial_work (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) :
    energySum s m Y γ M (trial s m Y γ M) - trial s m Y γ M 0 * constant s ≤
      gradeFactor s γ * Y^(2*s) / (M:ℝ)^2 := by
  have hγ := zero_lt_one.trans (grade_lower hs hg)
  have h := NonLocalLib.Kernel.Grading.layer_sum hM
    (mul_nonneg (gradeFactor_pos hs hγ).le (Real.rpow_nonneg hY.le (2*s))) hg
    (fun k => layerWork s m Y γ M (trial s m Y γ M) k +
      (payment s m Y γ M (k+1) - payment s m Y γ M k))
    (fun _ hk => layer_error hs hm hY hg hM hk)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,payment_top hM,payment_zero hs hm hY hγ,
    zero_sub,← sub_eq_add_neg] at h
  exact h

theorem bottom_power (hY : 0 < Y) (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) :
    level Y γ M 1 ^ (2*s) ≤ Y^(2*s)/(M:ℝ)^2 := by
  rw [level_power hY,Nat.cast_one,Real.one_rpow,mul_one]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)

theorem bottom_gap (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) :
    value s m Y 0 - trial s m Y γ M 0 ≤ constant s / (2*s) * (Y^(2*s) / (M:ℝ)^2) := by
  have hγ := zero_lt_one.trans (grade_lower hs hg)
  have h := near_bottom hs hm (level_range hY hγ hM (show 1 ≤ M from hM))
  exact h.trans (mul_le_mul_of_nonneg_left (bottom_power hY hg hM)
    (div_nonneg (constant_pos hs).le (by linarith [hs.1])))

def defect (s m Y γ : ℝ) (M : ℕ) (w : ℕ → ℝ) :=
  value s m Y 0 - 2 * w 0 + energySum s m Y γ M w / constant s

def verticalFactor (s γ : ℝ) :=
  constant s / (2*s) + gradeFactor s γ / constant s

theorem verticalFactor_pos (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < γ) : 0 < verticalFactor s γ :=
  add_pos (div_pos (constant_pos hs) (by linarith [hs.1]))
    (div_pos (gradeFactor_pos hs hg) (constant_pos hs))

theorem trial_error (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) :
    defect s m Y γ M (trial s m Y γ M) ≤ verticalFactor s γ * (Y^(2*s)/(M:ℝ)^2) := by
  have hw := div_le_div_of_nonneg_right (trial_work hs hm hY hg hM) (constant_pos hs).le
  rw [sub_div,mul_div_cancel_right₀ _ (constant_pos hs).ne'] at hw
  unfold defect verticalFactor
  rw [add_mul]
  apply le_trans _ (add_le_add (bottom_gap hs hm hY hg hM)
    (show energySum s m Y γ M (trial s m Y γ M) / constant s - trial s m Y γ M 0 ≤
      gradeFactor s γ / constant s * (Y^(2*s)/(M:ℝ)^2) by exact hw.trans_eq (by ring)))
  exact le_of_eq (by ring)

#print axioms trial_error

end NonLocalLib.Application.I6.Graded
