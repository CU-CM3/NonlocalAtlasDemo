module

public import NonLocalLib.Application.I6GradedStrongLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation on the same family of uniform vertical grids for all modes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}


def slot (Y r : ℝ) (M : ℕ) := ⌊r * (M:ℝ) / Y⌋₊

theorem slot_le (hY : 0 < Y) (hr : r ≤ Y) (M : ℕ) : slot Y r M ≤ M := by
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hY,mul_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

def snap (Y r : ℝ) (n : ℕ) := level Y 1 (n+1) (slot Y r (n+1))

theorem snapped_interval (hY : 0 < Y) (hr : 0 ≤ r) (n : ℕ) :
    snap Y r n ∈ Icc (r-Y/((n+1:ℕ):ℝ)) r := by
  let m : ℝ := ((n+1:ℕ):ℝ)
  have h : 0 < m := by unfold m; positivity
  rw [snap,level,Real.rpow_one,slot,← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ h).mpr
    rw [sub_mul,div_mul_cancel₀ _ h.ne']
    have he := (div_lt_iff₀ hY).mp (Nat.lt_floor_add_one (r*m/Y))
    change r*m - Y ≤ Y * (⌊r*m/Y⌋₊:ℝ)
    linarith only [he]
  · apply (div_le_iff₀ h).mpr
    rw [mul_comm]
    exact (le_div_iff₀ hY).mp (Nat.floor_le (by positivity))

theorem snap_limit (hY : 0 < Y) (hr : 0 ≤ r) : Tendsto (snap Y r) atTop (𝓝 r) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat Y).comp (tendsto_add_atTop_nat 1)
  have hl := (tendsto_const_nhds (x:=r)).sub h
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (snapped_interval hY hr n).1) (fun n => (snapped_interval hY hr n).2)

end Cylinder

end NonLocalLib.Application.I6.Graded
