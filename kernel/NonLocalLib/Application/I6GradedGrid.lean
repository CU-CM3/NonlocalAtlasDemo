module

public import NonLocalLib.Application.I6GradedProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The graded partition and a uniform neighboring-cell bound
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


def level (Y γ : ℝ) (M k : ℕ) := Y * ((k:ℝ) / (M:ℝ)) ^ γ

def ratio (γ : ℝ) := (2:ℝ)^γ

def meshFactor (γ : ℝ) := γ * (2:ℝ)^(γ-1)

theorem ratio_pos (γ : ℝ) : 0 < ratio γ := Real.rpow_pos_of_pos (by norm_num) _

theorem meshFactor_pos (hγ : 0 < γ) : 0 < meshFactor γ :=
  mul_pos hγ (Real.rpow_pos_of_pos (by norm_num) _)

theorem grade_lower (hs : s ∈ Ioo (0:ℝ) 1) (hg : 3 ≤ γ*(2*s)) : 1 < γ := by
  by_contra! h
  nlinarith [hs.1,hs.2]

theorem level_zero (hg : 0 < γ) (Y : ℝ) (M : ℕ) : level Y γ M 0 = 0 := by
  simp [level,Real.zero_rpow hg.ne']

theorem level_top (hM : 0 < M) (Y γ : ℝ) : level Y γ M M = Y := by
  simp [level, hM.ne']

theorem level_form (Y γ : ℝ) (M k : ℕ) :
    level Y γ M k = (Y / (M:ℝ)^γ) * (k:ℝ)^γ := by
  rw [level,Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

theorem level_strict (hY : 0 < Y) (hg : 0 < γ) (hM : 0 < M) :
    StrictMono (level Y γ M) := by
  intro i j hij
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [level_form,level_form]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (Nat.cast_nonneg _) (Nat.cast_lt.mpr hij) hg) (by positivity)

theorem level_pos (hY : 0 < Y) (hg : 0 < γ) (hM : 0 < M) (hk : 0 < k) :
    0 < level Y γ M k := by
  simpa only [level_zero hg] using level_strict hY hg hM hk

theorem level_range (hY : 0 < Y) (hg : 0 < γ) (hM : 0 < M) (hk : k ≤ M) :
    level Y γ M k ∈ Icc 0 Y := by
  have h := (level_strict hY hg hM).monotone
  exact ⟨by simpa only [level_zero hg] using h (Nat.zero_le k),
    by simpa only [level_top hM] using h hk⟩

theorem level_ratio (hY : 0 < Y) (hg : 0 < γ) (M : ℕ) (hk : 0 < k) :
    level Y γ M (k+1) ≤ ratio γ * level Y γ M k := by
  have h : (k:ℝ)+1 ≤ 2*(k:ℝ) := by
    have h1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  rw [level_form,level_form, Nat.cast_add, Nat.cast_one, mul_left_comm (ratio γ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _),ratio] using
    Real.rpow_le_rpow (show (0:ℝ) ≤ k+1 by positivity) h hg.le

end NonLocalLib.Application.I6.Graded
