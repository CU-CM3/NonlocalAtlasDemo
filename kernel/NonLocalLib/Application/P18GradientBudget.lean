module
public import NonLocalLib.Application.P18SurfaceBudget
public import NonLocalLib.Kernel.SectionGradient
public import NonLocalLib.Kernel.BulkScalar
public import NonLocalLib.Kernel.CombinedBudget
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Simultaneous control with the constants in (2.8)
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

theorem planar_volume : omega 2 = Real.pi := by
  rw [← omega_eq (show finrank ℝ (Body 2) = 2 from finrank_euclideanSpace_fin ..),Measure.real,
    EuclideanSpace.volume_ball_fin_two,ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]

theorem Variation.slope (h : Variation D J u) (hq : ‖q‖ = 1) :
    correctSlope (transverse 2) D u (direction q) (fun ξ x => ⟪h.grad x,direction q ξ⟫) := by
  intro ξ
  have he := dir_unit hq ξ
  have hd : finrank ℝ (Body 2) = 1+1 := finrank_euclideanSpace_fin ..
  filter_upwards [(h.directional he).interior_gradient hd he] with z hz
  filter_upwards [hz,ae_restrict_mem (h.domain.preimage
    (isometry_point he z).continuous).measurableSet] with t ht ha
  rw [indicator_of_mem (show NonLocalLib.Kernel.Slicing.point (direction q ξ) z t ∈ D from ha)] at ht
  exact ht

theorem stretch (x y c : ℝ≥0∞) (h : x + y ≤ c) :
    x + ENNReal.ofReal (Real.pi/2) * y ≤ ENNReal.ofReal (Real.pi/2) * c := by
  have hh : 1 ≤ ENNReal.ofReal (Real.pi/2) :=
    ENNReal.one_le_ofReal.mpr (by linarith [Real.pi_gt_three])
  refine le_trans ?_ (mul_le_mul_right h (ENNReal.ofReal (Real.pi/2)))
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left' hh) le_rfl

def fractureCost (h : Variation D J u) (a β : ℝ) (W : ℝ → ℝ) :=
  ENNReal.ofReal (Real.pi * a * radialMass 2 W) * gradientMass D h.grad +
    ENNReal.ofReal (2 * Real.pi * β * radialMass 2 W) * surface 1 (Body 2) J

-- claim: P18-t3-1@1
/-- The full spatial expression in (3.2) is bounded by π/2 times a
majorant for the projected costs, for a limit with the SBV structure.
No extra L² gradient or finite jump length is assumed. -/
theorem gradient_surface (h : Variation D J u) (hq : ‖q‖ = 1)
    (hj : Measurable W) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure 2 1 W) (direction q),
      FiniteSBV (windowSet D (direction q) p) ((transverse 2).sectionAt (direction q) u p))
    (hu : UpperBound (lineMeasure (bondMeasure 2 1 W) (direction q))
      (fun p => griffith (windowSet D (direction q) p) a β
        ((transverse 2).sectionAt (direction q) u p)) c) :
    fractureCost h a β W ≤ ENNReal.ofReal (Real.pi/2) * c := by
  have hh := combined_budget h.cover.covered rfl zero_lt_one hq zero_le_one hj hp hW h.domain
    ha hb (h.slope hq) (fun ξ => Integrable.inner_const h.density (direction q ξ))
    (h.matches hq _) hs hu
  rw [bulk_scalar h.density hj hp hW hq,← mul_assoc,← ENNReal.ofReal_mul ha,planar_volume,
    show a * (Real.pi * radialMass 2 W) = Real.pi * a * radialMass 2 W by ring] at hh
  rw [fractureCost,coefficient,mul_assoc (ENNReal.ofReal (Real.pi/2))]
  exact stretch _ _ _ hh

#print axioms planar_volume
#print axioms Variation.slope
#print axioms stretch
#print axioms gradient_surface

end NonLocalLib.Application.P18.ScalarSections
