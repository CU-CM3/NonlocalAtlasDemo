module
public import NonLocalLib.Kernel.TranslateTraces
public import NonLocalLib.Kernel.SliceFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic jump count controlled by a one-dimensional Griffith cost
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit

theorem sbv_jump_bound {D : Set ℝ} {w : ℝ → ℝ} {a b : ℝ}
    (hD : IsOpen D) (hw : FiniteSBV D w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal b * Measure.count (jumps D w) ≤ griffith D a b w := by
  obtain ⟨hi,R,_⟩ := hw
  rw [R.jumps_eq hD hi,Measure.count_apply_finset,R.griffith_eq hD,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hb]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left
    (mul_nonneg ha (integral_nonneg fun x => sq_nonneg _)))

#print axioms sbv_jump_bound

end NonLocalLib.Kernel.Slicing
