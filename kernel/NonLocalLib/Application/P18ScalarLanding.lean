module
public import NonLocalLib.Application.P18ScalarBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · A finite budget on the original transverse sections forces planar SBV
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19.IntegralGeometry
open NonLocalLib.Application.P19.BoundedDeformation
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x n : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ} {c : ℝ≥0∞}

variable {B : Basis (Fin 2) ℝ (Body 2)}

open NonLocalLib.Application.P19Slicing
variable {ξ : Body 2}

-- claim: P18-t3-1@2
/-- Establish the planar scalar representation and the bound, rather than
requiring an SBV representative or its jump length as input. The selection
of a basis requires a nonzero bond moment. -/
theorem planar_budget
    (hq : ‖q‖ = 1) (hj : Measurable W)
    (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ∈ Icc 0 K)
    (hrm : 0 < radialMass 2 W) (ha : 0 < a) (hβ : 0 < β)
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hi : IntegrableOn u U) (hM : 0 ≤ M) (hw : ∀ᵐ x ∂volume.restrict U, ‖u x‖ ≤ M)
    (hfin : c < ∞)
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure 2 1 W) (direction q),
      FiniteSBV (windowSet U (direction q) p) ((transverse 2).sectionAt (direction q) u p) ∧
      MemLp ((transverse 2).sectionAt (direction q) u p) ∞
        (volume.restrict (windowSet U (direction q) p)))
    (hu : UpperBound (lineMeasure (bondMeasure 2 1 W) (direction q))
      (fun p => griffith (windowSet U (direction q) p) a β
        ((transverse 2).sectionAt (direction q) u p)) c) :
    ∃ s : Variation U (genuineJump U u) u, Faithful s ∧
      fractureCost s a β W ≤ ENNReal.ofReal (Real.pi/2) * c := by
  have hp := fun t h => (hW t h).1
  have hm := separate_cost (direction_meas q) hfin hs hu
  obtain ⟨B,hB⟩ := bond_basis (P := LineCost U u a β) q zero_lt_one hj hp hrm hm
  have hD : BasisData U (fun y => duplicate (u y)) B := by
    intro i j _
    exact ray_cost ho hb hi hM hw ha hβ (hB i j).1 (hB i j).2
  obtain ⟨s,hs'⟩ := scalar_from_axes ho hi hD
  exact ⟨s,hs',gradient_surface s hq hj hp (fun t h => (hW t h).2)
    ha.le hβ.le (hs.mono fun _ h => h.1) hu⟩

#print axioms planar_budget

end NonLocalLib.Application.P18.ScalarSections
