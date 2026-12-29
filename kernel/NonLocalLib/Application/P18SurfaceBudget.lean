module
public import NonLocalLib.Application.P18ScalarVariation
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · From projected costs to the coefficient of the planar energy bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
open NonLocalLib.Kernel.SliceLimit (Body jumps direction dir_unit transverse)
variable {q e : Body 2} {K a β : ℝ} {W : ℝ → ℝ} {c : ℝ≥0∞}
variable {D J : Set (Body 2)} {u : Body 2 → ℝ}

open NonLocalLib.Kernel.SliceLimit

theorem transverse_volume : omega 1 = 2 := by
  rw [← omega_eq (show finrank ℝ ℝ = 1 from Module.finrank_self ℝ),
    Real.volume_real_ball zero_le_one,mul_one]

theorem coefficient (β r : ℝ) : ENNReal.ofReal (2 * Real.pi * β * r) =
    ENNReal.ofReal (Real.pi/2) * ENNReal.ofReal (β * (1 * (r * (2 * omega 1)))) := by
  rw [transverse_volume,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

-- claim: P18-t3-1@2
/-- Surface contribution to the boundedness in (3.2), for a limit with
the SBV representation. The normal projection integral contributes 4
in the plane. Multiplying its bound by π/2 controls the coefficient
in (2.8). This does not establish the SBV compactness step. -/
theorem surface_term (h : Variation D J u) (hq : ‖q‖ = 1)
    (hj : Measurable W) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure 2 1 W) (direction q),
      FiniteSBV (windowSet D (direction q) p) ((transverse 2).sectionAt (direction q) u p))
    (hu : UpperBound (lineMeasure (bondMeasure 2 1 W) (direction q))
      (fun p => griffith (windowSet D (direction q) p) a β
        ((transverse 2).sectionAt (direction q) u p)) c) :
    ENNReal.ofReal (2 * Real.pi * β * radialMass 2 W) * surface 1 (Body 2) J ≤
      ENNReal.ofReal (Real.pi/2) * c := by
  have hh := surface_budget h.cover.covered rfl zero_lt_one hq zero_le_one hj hp hW h.domain
    ha hb (h.matches hq _) hs hu
  rw [coefficient,mul_assoc]
  exact mul_le_mul_right hh _

#print axioms transverse_volume
#print axioms coefficient
#print axioms surface_term

end NonLocalLib.Application.P18.ScalarSections
