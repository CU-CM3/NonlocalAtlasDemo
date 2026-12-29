module
public import NonLocalLib.Application.P18AngularChord
public import NonLocalLib.Kernel.SlicePhysicalBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Exact bulk and surface coefficients from the planar angular integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {U O A : Set (Body 2)} {w : Body 2 → ℝ} {q e : Body 2}
    {J f : ℝ → ℝ} {a b K C M B ε : ℝ} {δ : ℕ → ℝ}

/-- One radial factor and one incidence projection occur in the
surface term. The angular integral of the absolute normal projection is 4. -/
def angularCost (s : Variation U A w) (a b : ℝ) (J : ℝ → ℝ) :=
  ENNReal.ofReal (Real.pi * a * radialMass 2 J) * gradientMass U s.grad +
  ENNReal.ofReal (4 * b * radialMass 2 J) * surface 1 (Body 2) A

def sectionCost (q : Body 2) (U : Set (Body 2)) (a b : ℝ) (J : ℝ → ℝ) (w : Body 2 → ℝ) :=
  (transverse 2).insideCost (bondMeasure 2 1 J) (direction q) U a b w

theorem Variation.cost_mean (s : Variation U A w) (hq : ‖q‖ = 1)
    (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ ξ, ∫⁻ z, ENNReal.ofReal a * s.lineSquare (direction q ξ) z +
        ENNReal.ofReal b * encounters (direction q ξ) A z ∂volume
      ∂bondMeasure 2 1 J) = angularCost s a b J := by
  have hK := (hJ 0 ⟨le_rfl,zero_lt_one⟩).1.trans (hJ 0 ⟨le_rfl,zero_lt_one⟩).2
  have hp := fun t ht => (hJ t ht).1
  have hu := fun t ht => (hJ t ht).2
  let := weight_finite 2 zero_le_one hK hu
  have hm : Measurable (fun ξ => ENNReal.ofReal a *
      bulkMass U (fun x => ⟪s.grad x,direction q ξ⟫)) := by
    have hg : Continuous (fun p : Body 2 × Body 2 => ⟪p.2,p.1⟫) := by fun_prop
    exact measurable_const.mul (bulk_measurable (u := s.grad) (D := U) (e := direction q)
      (g := fun p : Body 2 × Body 2 => ⟪p.2,p.1⟫)
      s.density.aemeasurable (direction_meas q) hg.measurable)
  simp_rw [s.line_mean (dir_unit hq _) a b]
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    s.cover.covered.bond_area rfl zero_lt_one hq zero_le_one hj hp hu,
    bulk_scalar s.density hj hp hu hq,← mul_assoc,← ENNReal.ofReal_mul ha,
    ← mul_assoc (ENNReal.ofReal b),← ENNReal.ofReal_mul hb,planar_volume,
    transverse_volume, show a * (Real.pi * radialMass 2 J) = Real.pi * a * radialMass 2 J by ring,
    show b * (1 * (radialMass 2 J * (2*2))) = 4*b*radialMass 2 J by ring]
  rfl

#print axioms Variation.cost_mean

end NonLocalLib.Application.P18.ScalarSections
