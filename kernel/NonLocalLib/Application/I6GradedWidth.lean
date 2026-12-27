module

public import NonLocalLib.Application.I6GradedGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit estimates on the widths of the graded layers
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


theorem adjacent_power (hy : 1 ≤ y) (hg : 1 ≤ γ) :
    (y+1)^γ - y^γ ≤ meshFactor γ * y^γ / y := by
  have hp : 0 < y := by linarith
  have hc : ContinuousOn (fun t : ℝ => t^γ) (Icc y (y+1)) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (hp.trans_le hx.1).ne')
  have hd (x : ℝ) (hx : x ∈ Ioo y (y+1)) :
      HasDerivAt (fun t : ℝ => t^γ) (γ*x^(γ-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (hp.trans hx.1).ne')
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ (by linarith) hc hd
  simp only [add_sub_cancel_left,div_one] at he
  have h := Real.rpow_le_rpow (hp.trans hx.1).le (show x ≤ 2*y by linarith [hx.2])
    (sub_nonneg.mpr hg)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,Real.rpow_sub hp,Real.rpow_one] at h
  rw [← he]
  apply (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ γ)).trans_eq
  unfold meshFactor
  ring

theorem layer_width (hY : 0 < Y) (hg : 1 ≤ γ) (M : ℕ) (hk : 0 < k) :
    level Y γ M (k+1) - level Y γ M k ≤ meshFactor γ * level Y γ M k / k := by
  rw [level_form,level_form, Nat.cast_add,Nat.cast_one,← mul_sub]
  apply (mul_le_mul_of_nonneg_left (adjacent_power (by exact_mod_cast hk : (1:ℝ) ≤ (k:ℝ)) hg)
    (show 0 ≤ Y / (M:ℝ)^γ by positivity)).trans_eq
  ring

theorem level_power (hY : 0 < Y) (M k : ℕ) (γ s : ℝ) :
    level Y γ M k ^ (2*s) = Y ^ (2*s) * (k:ℝ) ^ (γ*(2*s)) / (M:ℝ) ^ (γ*(2*s)) := by
  rw [level,Real.mul_rpow hY.le (by positivity),← Real.rpow_mul (by positivity),
    Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

theorem level_power_div (hY : 0 < Y) (M : ℕ) (hk : 0 < k) (γ s : ℝ) :
    level Y γ M k ^ (2*s) / (k:ℝ)^3 =
      Y^(2*s) * (k:ℝ)^(γ*(2*s)-3) / (M:ℝ)^(γ*(2*s)) := by
  rw [level_power hY,Real.rpow_sub (Nat.cast_pos.mpr hk : 0 < (k:ℝ)),
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

end NonLocalLib.Application.I6.Graded
