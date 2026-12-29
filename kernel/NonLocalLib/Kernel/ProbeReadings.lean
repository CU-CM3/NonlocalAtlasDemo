module
public import NonLocalLib.Kernel.CylinderProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability and one common Lebesgue representative for all rational probes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {g : Screen e → ℝ} {a b c s t M : ℝ} {y z : Screen e}

variable {v : E → ℝ}
def readLine (e : E) (v : E → ℝ) (z : Screen e) (t : ℝ) := v (point e z t)

theorem probe_readings (he : ‖e‖ = 1) (hi : Integrable v volume) (c r : ℝ) :
    Integrable (fun z => reading (readLine e v z) c r) volume := by
  have hf := split_integrable he hi
  have hp : AEStronglyMeasurable (fun p : ℝ × Screen e => probe c r p.1) (volume.prod volume) :=
    ((probe_smooth c r).continuous.comp continuous_fst).aestronglyMeasurable
  have hm := hf.mul_bdd hp (c:=1) (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (probe_bound _ _ _).1]; exact (probe_bound _ _ _).2)
  exact hm.integral_prod_right

theorem probe_points (he : ‖e‖ = 1) (hi : Integrable v volume) :
    ∀ᵐ z : Screen e ∂volume, Integrable (readLine e v z) volume ∧
      ∀ c r : ℚ, screenPoint (fun y => reading (readLine e v y) c r) z := by
  refine (split_integrable he hi).prod_left_ae.and (ae_all_iff.mpr fun c =>
    ae_all_iff.mpr fun r => screenPoint.ae (probe_readings he hi c r))

theorem readings_action (he : ‖e‖ = 1)
    (hg : ContDiff ℝ 1 g) (q : NonLocalLib.Kernel.SliceLimit.Test (Icc a b))
    (p : Screen e)
    (hv : Integrable (fun x => v x * fderiv ℝ (cylinder e g q.φ) x p.val) volume) :
    (∫ x, v x * fderiv ℝ (cylinder e g q.φ) x p.val) =
      ∫ z, (∫ t, readLine e v z t * q.φ t) * fderiv ℝ g z p := by
  rw [split_integral he hv]
  simp only [cylinder_horizontal he hg q,readLine,← mul_assoc,integral_mul_const]

#print axioms probe_readings
#print axioms probe_points
#print axioms readings_action

end NonLocalLib.Kernel.Slicing
