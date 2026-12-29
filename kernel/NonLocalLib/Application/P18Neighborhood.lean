module
public import NonLocalLib.Application.P18AntiplaneLimit
public import NonLocalLib.Application.P18SectionsMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Equivalence to the whole-neighborhood normalization below (2.23)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

open NonLocalLib.Application.P18.Sections

-- claim: P18-t3-1@2
/-- The extra qualification in the displayed statement is exactly the
normalizability of the full neighborhood. Nonnegativity by itself would
also allow zero interaction on almost every bond. -/
theorem neighborhood_iff (hp : ∀ t ∈ Icc 0 1, 0 ≤ W t) :
    fraction W (ball (0:Body 2) 1) = 1 ↔ 0 < radialMass 2 W := by
  refine ⟨weight_pos hp,fun h => ?_⟩
  have hm : 0 < mass W := by
    rw [radial]
    change 0 < 2 * Real.pi * radialMass 2 W
    positivity
  have he : (∫ y in ball (0:Body 2) 1, (ball (0:Body 2) 1).indicator (fun z => ‖z‖ * W ‖z‖) y) =
      mass W := setIntegral_congr_fun measurableSet_ball fun _ hx => indicator_of_mem hx _
  rw [fraction,he,div_mul_cancel₀ _ hm.ne']

theorem zero_not_normalized : fraction (fun _ => 0) (ball (0:Body 2) 1) ≠ 1 := by
  rw [ne_eq,neighborhood_iff (by simp)]
  simp [radialMass]

#print axioms neighborhood_iff
#print axioms zero_not_normalized

end NonLocalLib.Application.P18.ScalarSections
